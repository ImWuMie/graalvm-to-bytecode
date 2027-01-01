use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::path::PathBuf;

use g2b_arch::{
    ConditionCode, DecodedInstruction, InstructionDecoder, MemOperand, OpKind, Operand, RegId,
    TargetAbi,
};
use g2b_binary::BinaryImage;
use g2b_svm::{CompiledMethod, DynamicHubInfo, HeapGraphReader, HeapGraphValue, SvmMetadata};
use serde::{Deserialize, Serialize};

use crate::field_resolve::{
    FieldPrimEvidence, FieldResolvePass, FieldSkeleton, SWING_COMPONENT, SWING_EVENT_OBJECT,
    SWING_JCOMPONENT, SWING_JDIALOG, SWING_JFRAME, SWING_JROOT_PANE,
};
use crate::jdk_catalog::{JdkApiCatalog, JdkSymbols};
use crate::jir::{BlockId, LocalId};
use crate::lambda::LambdaDesugarPass;
use crate::opt::JirOptimizePass;
use crate::parallel::ParallelRunner;
use crate::simplify::CfgSimplifyPass;
use crate::stackify::StackifyPass;
use crate::types::sanitize_internal_name;
use crate::{
    BinaryOp, EmbeddedResource, FieldSpec, InvokeKind, IrError, IrResult, JavaType, JirBlock,
    JirClass, JirCmp, JirExceptionHandler, JirExpr, JirLocal, JirMethod, JirModule, JirStmt,
    JirTerminator, LiftDiagnostic, MachineBlock, MachineCfg, MethodSignature, SignatureResolver,
    StaticInitValue, SystemStream, UnaryOp,
};

mod receiver_fields;
use receiver_fields::{FieldLoad, ReceiverField, ReceiverUse, StackArguments};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClassFilter {
    include_prefixes: Vec<String>,
    exclude_prefixes: Vec<String>,
}

impl ClassFilter {
    pub fn default_app_filter() -> Self {
        Self {
            include_prefixes: Vec::new(),
            exclude_prefixes: vec![
                "java.".to_string(),
                "javax.".to_string(),
                "jdk.".to_string(),
                "sun.".to_string(),
                "com.sun.".to_string(),
                "com.oracle.svm.".to_string(),
                "com.oracle.graal.".to_string(),
                "org.graalvm.".to_string(),
                "org.jcp.".to_string(),
                "org.xml.".to_string(),
                "org.w3c.".to_string(),
                "org.ietf.".to_string(),
            ],
        }
    }

    pub fn new(include_prefixes: Vec<String>, exclude_prefixes: Vec<String>) -> Self {
        Self {
            include_prefixes,
            exclude_prefixes,
        }
    }

    pub fn should_export(&self, class_name: &str) -> bool {
        if class_name.is_empty() || class_name.starts_with('[') {
            return false;
        }
        if !self.include_prefixes.is_empty() {
            return self
                .include_prefixes
                .iter()
                .any(|p| class_name.starts_with(p));
        }
        !self
            .exclude_prefixes
            .iter()
            .any(|p| class_name.starts_with(p))
    }
}

#[derive(Debug, Clone)]
pub struct LiftOptions {
    filter: ClassFilter,
    strict: bool,
    target_java_override: Option<u16>,
    ct_sym: Option<PathBuf>,
}

impl LiftOptions {
    pub fn new(filter: ClassFilter, strict: bool, target_java_override: Option<u16>) -> Self {
        Self {
            filter,
            strict,
            target_java_override,
            ct_sym: None,
        }
    }

    pub fn with_ct_sym(mut self, path: impl Into<PathBuf>) -> Self {
        self.ct_sym = Some(path.into());
        self
    }

    pub fn get_filter(&self) -> &ClassFilter {
        &self.filter
    }

    pub fn is_strict(&self) -> bool {
        self.strict
    }

    pub fn get_target_java_override(&self) -> Option<u16> {
        self.target_java_override
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum MachineLoc {
    Reg(RegId),
    Stack(i64),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum AbstractVal {
    Uninit,
    Int,
    Long,
    Float,
    Double,
    Ref(JavaType),
    Null,
    StaticPrimBase(usize),
    StaticObjBase(usize),
    HeapString(String),
    // A string literal and an erased reference meet at a branch (for
    // example, the null fallback of an inlined string concatenation).
    // Keep an Object local until an access to String.value confirms its use.
    StringJoin,
    // A known non-string joined the same value. Further literals cannot
    // restore the string layout without a cast.
    MixedRef,
    HeapClass(String),
    HeapHydrated(usize, JavaType),
    StringBytesView,
    ArrayListElementsView,
    ArrayListItrProxy,
    ItrHasNextView,
    JComponentListenerListView(JavaType),
    MapValueProxy,
    ClassInitInfo,
    ObjectHubOf {
        source_loc: MachineLoc,
        source_type: JavaType,
    },
    ObjectTypeIdOf {
        source_loc: MachineLoc,
        source_type: JavaType,
        slot_off: u16,
    },
    ObjectTypeIdOffset {
        source_loc: MachineLoc,
        source_type: JavaType,
        slot_off: u16,
        base_type_id: u16,
    },
    VtableTarget {
        receiver_type: JavaType,
        vtable_slot: usize,
    },
}

impl AbstractVal {
    fn to_java_type(&self) -> Option<JavaType> {
        match self {
            AbstractVal::Uninit
            | AbstractVal::StaticPrimBase(_)
            | AbstractVal::StaticObjBase(_)
            | AbstractVal::ClassInitInfo
            | AbstractVal::ObjectHubOf { .. }
            | AbstractVal::ObjectTypeIdOf { .. }
            | AbstractVal::ObjectTypeIdOffset { .. }
            | AbstractVal::VtableTarget { .. } => None,
            AbstractVal::Int => Some(JavaType::Int),
            AbstractVal::Long => Some(JavaType::Long),
            AbstractVal::Float => Some(JavaType::Float),
            AbstractVal::Double => Some(JavaType::Double),
            AbstractVal::Ref(t) | AbstractVal::HeapHydrated(_, t) => Some(t.clone()),
            AbstractVal::Null
            | AbstractVal::MapValueProxy
            | AbstractVal::StringJoin
            | AbstractVal::MixedRef => Some(JavaType::Object("java/lang/Object".to_string())),
            AbstractVal::HeapString(_) => Some(JavaType::Object("java/lang/String".to_string())),
            AbstractVal::HeapClass(_) => Some(JavaType::Object("java/lang/Class".to_string())),
            AbstractVal::StringBytesView => Some(JavaType::Array(Box::new(JavaType::Byte))),
            AbstractVal::ArrayListElementsView => {
                Some(JavaType::Object("java/util/ArrayList".to_string()))
            }
            AbstractVal::ArrayListItrProxy | AbstractVal::ItrHasNextView => {
                Some(JavaType::Object("java/util/Iterator".to_string()))
            }
            AbstractVal::JComponentListenerListView(t) => Some(t.clone()),
        }
    }

    fn is_ref_like(&self) -> bool {
        matches!(
            self,
            AbstractVal::Ref(_)
                | AbstractVal::Null
                | AbstractVal::HeapString(_)
                | AbstractVal::StringJoin
                | AbstractVal::MixedRef
                | AbstractVal::HeapClass(_)
                | AbstractVal::HeapHydrated(_, _)
                | AbstractVal::StringBytesView
                | AbstractVal::ArrayListElementsView
                | AbstractVal::ArrayListItrProxy
                | AbstractVal::ItrHasNextView
                | AbstractVal::JComponentListenerListView(_)
                | AbstractVal::MapValueProxy
        )
    }

    fn has_string_layout(&self) -> bool {
        matches!(self, Self::HeapString(_) | Self::StringJoin)
            || matches!(self, Self::Ref(JavaType::Object(c)) if c == "java/lang/String")
    }

    fn join(&self, other: &Self, skeleton: &FieldSkeleton) -> Self {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (AbstractVal::Uninit, x) | (x, AbstractVal::Uninit) => x.clone(),
            (Self::Null, Self::HeapString(_)) | (Self::HeapString(_), Self::Null) => {
                Self::Ref(JavaType::Object("java/lang/String".into()))
            }
            (AbstractVal::Null, x) | (x, AbstractVal::Null) if x.is_ref_like() => x.clone(),
            (Self::HeapString(_), Self::Ref(JavaType::Object(c)))
            | (Self::Ref(JavaType::Object(c)), Self::HeapString(_))
                if c == "java/lang/Object" =>
            {
                Self::StringJoin
            }
            (Self::StringJoin, v) | (v, Self::StringJoin)
                if v.has_string_layout()
                    || matches!(v, Self::Ref(JavaType::Object(c)) if c == "java/lang/Object") =>
            {
                Self::StringJoin
            }
            (Self::StringJoin | Self::MixedRef, v) | (v, Self::StringJoin | Self::MixedRef)
                if v.is_ref_like() =>
            {
                Self::MixedRef
            }
            (AbstractVal::HeapString(_), AbstractVal::HeapString(_)) => {
                AbstractVal::Ref(JavaType::Object("java/lang/String".to_string()))
            }
            (AbstractVal::HeapString(_), AbstractVal::Ref(JavaType::Object(c)))
            | (AbstractVal::Ref(JavaType::Object(c)), AbstractVal::HeapString(_))
                if c == "java/lang/String" =>
            {
                AbstractVal::Ref(JavaType::Object("java/lang/String".to_string()))
            }
            (
                AbstractVal::JComponentListenerListView(a),
                AbstractVal::JComponentListenerListView(b),
            ) => AbstractVal::JComponentListenerListView(skeleton.lca_type(a, b)),
            (
                AbstractVal::ObjectHubOf {
                    source_loc: l1,
                    source_type: t1,
                },
                AbstractVal::ObjectHubOf {
                    source_loc: l2,
                    source_type: t2,
                },
            ) if l1 == l2 => AbstractVal::ObjectHubOf {
                source_loc: *l1,
                source_type: skeleton.lca_type(t1, t2),
            },
            (
                AbstractVal::ObjectTypeIdOf {
                    source_loc: l1,
                    source_type: t1,
                    slot_off: s1,
                },
                AbstractVal::ObjectTypeIdOf {
                    source_loc: l2,
                    source_type: t2,
                    slot_off: s2,
                },
            ) if l1 == l2 && s1 == s2 => AbstractVal::ObjectTypeIdOf {
                source_loc: *l1,
                source_type: skeleton.lca_type(t1, t2),
                slot_off: *s1,
            },
            (
                AbstractVal::ObjectTypeIdOffset {
                    source_loc: l1,
                    source_type: t1,
                    slot_off: s1,
                    base_type_id: b1,
                },
                AbstractVal::ObjectTypeIdOffset {
                    source_loc: l2,
                    source_type: t2,
                    slot_off: s2,
                    base_type_id: b2,
                },
            ) if l1 == l2 && s1 == s2 && b1 == b2 => AbstractVal::ObjectTypeIdOffset {
                source_loc: *l1,
                source_type: skeleton.lca_type(t1, t2),
                slot_off: *s1,
                base_type_id: *b1,
            },
            (a, b) if a.is_ref_like() && b.is_ref_like() => {
                let ta = a
                    .to_java_type()
                    .unwrap_or(JavaType::Object("java/lang/Object".into()));
                let tb = b
                    .to_java_type()
                    .unwrap_or(JavaType::Object("java/lang/Object".into()));
                AbstractVal::Ref(skeleton.lca_type(&ta, &tb))
            }
            (AbstractVal::Int, AbstractVal::Long) | (AbstractVal::Long, AbstractVal::Int) => {
                AbstractVal::Long
            }
            (AbstractVal::Float, AbstractVal::Float) => AbstractVal::Float,
            (AbstractVal::Double, AbstractVal::Double) => AbstractVal::Double,
            _ => AbstractVal::Int,
        }
    }

    fn join_in_place(&mut self, other: &Self, skeleton: &FieldSkeleton) -> bool {
        if *self == *other || *other == AbstractVal::Uninit {
            return false;
        }
        if *self == AbstractVal::Uninit {
            *self = other.clone();
            return true;
        }
        let joined = self.join(other, skeleton);
        if joined != *self {
            *self = joined;
            true
        } else {
            false
        }
    }
}

#[derive(Debug, Clone)]
struct AbstractState {
    regs: [AbstractVal; RegId::COUNT],
    stack: HashMap<i64, AbstractVal>,
}

impl AbstractState {
    fn new() -> Self {
        Self {
            regs: std::array::from_fn(|_| AbstractVal::Uninit),
            stack: HashMap::new(),
        }
    }

    fn get(&self, loc: &MachineLoc) -> Option<&AbstractVal> {
        match loc {
            MachineLoc::Reg(r) => match &self.regs[r.index()] {
                AbstractVal::Uninit => None,
                v => Some(v),
            },
            MachineLoc::Stack(off) => match self.stack.get(off) {
                Some(AbstractVal::Uninit) | None => None,
                Some(v) => Some(v),
            },
        }
    }

    fn contains_key(&self, loc: &MachineLoc) -> bool {
        self.get(loc).is_some()
    }

    fn insert(&mut self, loc: MachineLoc, val: AbstractVal) {
        match loc {
            MachineLoc::Reg(r) => {
                self.regs[r.index()] = val;
            }
            MachineLoc::Stack(off) => {
                if val == AbstractVal::Uninit {
                    self.stack.remove(&off);
                } else {
                    self.stack.insert(off, val);
                }
            }
        }
    }

    fn remove(&mut self, loc: &MachineLoc) {
        match loc {
            MachineLoc::Reg(r) => {
                self.regs[r.index()] = AbstractVal::Uninit;
            }
            MachineLoc::Stack(off) => {
                self.stack.remove(off);
            }
        }
    }

    fn join_from(
        &mut self,
        src: &AbstractState,
        skip_rax: bool,
        narrow: Option<(MachineLoc, &AbstractVal)>,
        skeleton: &FieldSkeleton,
    ) -> bool {
        let mut changed = false;
        let rax_idx = RegId::Rax.index();
        for i in 0..RegId::COUNT {
            if skip_rax && i == rax_idx {
                continue;
            }
            let src_val = match narrow {
                Some((MachineLoc::Reg(nr), nv)) if nr.index() == i => nv,
                _ => &src.regs[i],
            };
            if self.regs[i].join_in_place(src_val, skeleton) {
                changed = true;
            }
        }
        let mut handled_stack_narrow = false;
        for (&off, val) in &src.stack {
            let src_val = match narrow {
                Some((MachineLoc::Stack(noff), nv)) if noff == off => {
                    handled_stack_narrow = true;
                    nv
                }
                _ => val,
            };
            if *src_val == AbstractVal::Uninit {
                continue;
            }
            match self.stack.get_mut(&off) {
                Some(existing) => {
                    if existing.join_in_place(src_val, skeleton) {
                        changed = true;
                    }
                }
                None => {
                    self.stack.insert(off, src_val.clone());
                    changed = true;
                }
            }
        }
        if !handled_stack_narrow
            && let Some((MachineLoc::Stack(noff), nv)) = narrow
            && *nv != AbstractVal::Uninit
        {
            match self.stack.get_mut(&noff) {
                Some(existing) => {
                    if existing.join_in_place(nv, skeleton) {
                        changed = true;
                    }
                }
                None => {
                    self.stack.insert(noff, nv.clone());
                    changed = true;
                }
            }
        }
        changed
    }

    fn sorted_keys(&self) -> Vec<MachineLoc> {
        let mut keys = Vec::with_capacity(16 + self.stack.len());
        for (i, v) in self.regs.iter().enumerate() {
            if *v != AbstractVal::Uninit {
                keys.push(MachineLoc::Reg(RegId::ALL[i]));
            }
        }
        for (&off, v) in &self.stack {
            if *v != AbstractVal::Uninit {
                keys.push(MachineLoc::Stack(off));
            }
        }
        keys.sort();
        keys
    }

    fn collect_matching_locs(&self, pred: impl Fn(&AbstractVal) -> bool) -> Vec<MachineLoc> {
        let mut out = Vec::new();
        for (i, v) in self.regs.iter().enumerate() {
            if *v != AbstractVal::Uninit && pred(v) {
                out.push(MachineLoc::Reg(RegId::ALL[i]));
            }
        }
        for (&off, v) in &self.stack {
            if *v != AbstractVal::Uninit && pred(v) {
                out.push(MachineLoc::Stack(off));
            }
        }
        out.sort();
        out
    }
}

#[derive(Debug, Clone)]
struct FlagState {
    lhs: JirExpr,
    rhs: JirExpr,
    is_ref_cmp: bool,
    narrow_on_eq: Option<(MachineLoc, String)>,
    is_type_id_range: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MemSignKind {
    Neutral,
    ZeroExtend,
    SignExtend,
}

// SVM keeps reference and primitive statics in different arrays. Their
// displacements may coincide even in the same method.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum StaticStorage {
    Primitive,
    Object,
}

struct StaticObjectInfo {
    initial: Option<usize>,
    stream: Option<SystemStream>,
    ty: JavaType,
}

#[derive(Default)]
struct DiscoveredFields {
    static_fields: BTreeMap<(String, usize, StaticStorage), FieldSpec>,
    instance_fields: BTreeMap<(String, usize), FieldSpec>,
    hydrated_fields: BTreeMap<(String, usize), FieldSpec>,
    prim_evidence: HashMap<(String, usize), FieldPrimEvidence>,
    blobs: Vec<EmbeddedResource>,
    receiver_uses: Vec<ReceiverUse>,
    output_stores: HashMap<u64, String>,
}

impl DiscoveredFields {
    // Both the initial pass and selective re-lifting merge in method order.
    // Keep the first declaration and widen a conflicting primitive to Object.
    fn merge(&mut self, delta: Self, seen_blobs: &mut HashSet<String>) {
        self.receiver_uses.extend(delta.receiver_uses);
        self.output_stores.extend(delta.output_stores);
        for (key, evidence) in delta.prim_evidence {
            self.prim_evidence.entry(key).or_default().merge(&evidence);
        }
        for (key, spec) in delta.static_fields {
            self.static_fields.entry(key).or_insert(spec);
        }
        for (key, spec) in delta.hydrated_fields {
            self.hydrated_fields.entry(key).or_insert(spec);
        }
        for blob in delta.blobs {
            if seen_blobs.insert(blob.get_path().to_string()) {
                self.blobs.push(blob);
            }
        }
        for (key, spec) in delta.instance_fields {
            let offset = key.1;
            self.instance_fields
                .entry(key)
                .and_modify(|existing| {
                    if !existing.get_java_type().is_reference()
                        && spec.get_java_type().is_reference()
                    {
                        *existing = FieldSpec::new(
                            existing.get_name().to_string(),
                            JavaType::Object("java/lang/Object".to_string()),
                            false,
                            0x0001,
                            offset,
                            None,
                        );
                    }
                })
                .or_insert(spec);
        }
    }
}

struct MethodFields<'a> {
    skeleton: &'a FieldSkeleton,
    existing_instance_fields: Option<&'a BTreeMap<(String, usize), FieldSpec>>,
    discovered: DiscoveredFields,
    trace: receiver_fields::Trace,
}

impl<'a> MethodFields<'a> {
    fn new(
        skeleton: &'a FieldSkeleton,
        existing_instance_fields: Option<&'a BTreeMap<(String, usize), FieldSpec>>,
    ) -> Self {
        Self {
            skeleton,
            existing_instance_fields,
            discovered: DiscoveredFields::default(),
            trace: receiver_fields::Trace::default(),
        }
    }

    fn record_prim_load(
        &mut self,
        owner: &str,
        byte_offset: usize,
        width_bytes: u8,
        sign_kind: MemSignKind,
    ) {
        let ev = self
            .discovered
            .prim_evidence
            .entry((owner.to_string(), byte_offset))
            .or_default();
        match width_bytes {
            1 => match sign_kind {
                MemSignKind::ZeroExtend => ev.seen_load_u8 = true,
                MemSignKind::SignExtend => ev.seen_load_i8 = true,
                MemSignKind::Neutral => ev.seen_w1 = true,
            },
            2 => match sign_kind {
                MemSignKind::ZeroExtend => ev.seen_load_u16 = true,
                MemSignKind::SignExtend => ev.seen_load_i16 = true,
                MemSignKind::Neutral => ev.seen_w2 = true,
            },
            8 => ev.seen_int64 = true,
            _ => ev.seen_int32 = true,
        }
    }

    fn record_prim_store(
        &mut self,
        owner: &str,
        byte_offset: usize,
        width_bytes: u8,
        imm: Option<i64>,
    ) {
        let ev = self
            .discovered
            .prim_evidence
            .entry((owner.to_string(), byte_offset))
            .or_default();
        match width_bytes {
            1 => {
                ev.seen_store_1 = true;
                if let Some(v) = imm
                    && v != 0
                    && v != 1
                {
                    ev.seen_non_bool = true;
                }
            }
            2 => ev.seen_store_2 = true,
            8 => {
                if imm != Some(0) {
                    ev.seen_int64 = true;
                }
            }
            _ => ev.seen_int32 = true,
        }
    }

    fn record_prim_fp(&mut self, owner: &str, byte_offset: usize, is_double: bool) {
        let ev = self
            .discovered
            .prim_evidence
            .entry((owner.to_string(), byte_offset))
            .or_default();
        if is_double {
            ev.seen_float64 = true;
        } else {
            ev.seen_float32 = true;
        }
    }

    fn register_static_prim(
        &mut self,
        owner: &str,
        heap_array_off: usize,
        byte_offset: usize,
        ty: JavaType,
        meta: &SvmMetadata,
    ) -> (String, String) {
        let name = format!("s_prim_0x{byte_offset:x}");
        let spec = self
            .discovered
            .static_fields
            .entry((owner.to_string(), byte_offset, StaticStorage::Primitive))
            .or_insert_with(|| {
                let init = match ty {
                    JavaType::Long => meta
                        .get_heap()
                        .read_i64(heap_array_off + byte_offset)
                        .ok()
                        .map(StaticInitValue::Long),
                    _ => meta
                        .get_heap()
                        .read_i32(heap_array_off + byte_offset)
                        .ok()
                        .map(StaticInitValue::Int),
                };
                FieldSpec::new(name.clone(), ty, true, 0x0009, byte_offset, init)
            });
        (
            spec.get_name().to_string(),
            spec.get_java_type().get_descriptor(),
        )
    }

    fn register_static_obj(
        &mut self,
        owner: &str,
        initial: Option<usize>,
        byte_offset: usize,
        meta: &SvmMetadata,
    ) -> (String, String) {
        let name = format!("s_obj_0x{byte_offset:x}");
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        let spec = self
            .discovered
            .static_fields
            .entry((owner.to_string(), byte_offset, StaticStorage::Object))
            .or_insert_with(|| {
                let init = initial.map(|off| match self.skeleton.system_stream_at(off) {
                    Some(stream) => StaticInitValue::SystemStream(stream),
                    None => StaticInitValue::Hydrated(HeapGraphReader::read_object(meta, off)),
                });
                FieldSpec::new(name.clone(), obj_ty, true, 0x0009, byte_offset, init)
            });
        (
            spec.get_name().to_string(),
            spec.get_java_type().get_descriptor(),
        )
    }

    fn register_hydrated_object(
        &mut self,
        host_owner: &str,
        heap_off: usize,
        ty: JavaType,
        meta: &SvmMetadata,
        needs_jdk_bridge: &mut bool,
    ) -> (String, String) {
        let name = format!("h_obj_0x{heap_off:x}");
        let spec = self
            .discovered
            .hydrated_fields
            .entry((host_owner.to_string(), heap_off))
            .or_insert_with(|| {
                let graph = HeapGraphReader::read_object(meta, heap_off);
                let init = match graph {
                    HeapGraphValue::IntArray(ref arr) if arr.len() > 256 => {
                        *needs_jdk_bridge = true;
                        let res_name = format!("META-INF/g2b/blob_0x{heap_off:x}.bin");
                        let mut raw = Vec::with_capacity(arr.len() * 4);
                        for &v in arr {
                            raw.extend_from_slice(&v.to_be_bytes());
                        }
                        self.discovered
                            .blobs
                            .push(EmbeddedResource::new(res_name.clone(), raw));
                        Some(StaticInitValue::HeapBlob {
                            resource_name: res_name,
                            elem_type: JavaType::Int,
                        })
                    }
                    HeapGraphValue::ByteArray(ref arr) if arr.len() > 512 => {
                        *needs_jdk_bridge = true;
                        let res_name = format!("META-INF/g2b/blob_0x{heap_off:x}.bin");
                        self.discovered
                            .blobs
                            .push(EmbeddedResource::new(res_name.clone(), arr.clone()));
                        Some(StaticInitValue::HeapBlob {
                            resource_name: res_name,
                            elem_type: JavaType::Byte,
                        })
                    }
                    HeapGraphValue::LongArray(ref arr) if arr.len() > 128 => {
                        *needs_jdk_bridge = true;
                        let res_name = format!("META-INF/g2b/blob_0x{heap_off:x}.bin");
                        let mut raw = Vec::with_capacity(arr.len() * 8);
                        for &v in arr {
                            raw.extend_from_slice(&v.to_be_bytes());
                        }
                        self.discovered
                            .blobs
                            .push(EmbeddedResource::new(res_name.clone(), raw));
                        Some(StaticInitValue::HeapBlob {
                            resource_name: res_name,
                            elem_type: JavaType::Long,
                        })
                    }
                    HeapGraphValue::DoubleArray(ref arr) if arr.len() > 128 => {
                        *needs_jdk_bridge = true;
                        let res_name = format!("META-INF/g2b/blob_0x{heap_off:x}.bin");
                        let mut raw = Vec::with_capacity(arr.len() * 8);
                        for &v in arr {
                            raw.extend_from_slice(&v.to_bits().to_be_bytes());
                        }
                        self.discovered
                            .blobs
                            .push(EmbeddedResource::new(res_name.clone(), raw));
                        Some(StaticInitValue::HeapBlob {
                            resource_name: res_name,
                            elem_type: JavaType::Double,
                        })
                    }
                    other => Some(StaticInitValue::Hydrated(other)),
                };
                FieldSpec::new(name.clone(), ty, true, 0x0009, heap_off, init)
            });
        (
            spec.get_name().to_string(),
            spec.get_java_type().get_descriptor(),
        )
    }

    fn register_instance_field(
        &mut self,
        owner: &str,
        byte_offset: usize,
        ty: JavaType,
    ) -> (String, String) {
        let name = format!("f_0x{byte_offset:x}");
        let key = (owner.to_string(), byte_offset);
        let eff_ty = if self.skeleton.is_known_reference_offset(owner, byte_offset) == Some(true)
            && !ty.is_reference()
        {
            JavaType::Object("java/lang/Object".to_string())
        } else {
            ty
        };
        if let Some(existing) = self.discovered.instance_fields.get_mut(&key) {
            if !existing.get_java_type().is_reference() && eff_ty.is_reference() {
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                *existing = FieldSpec::new(name.clone(), obj_ty, false, 0x0001, byte_offset, None);
            }
            return (
                existing.get_name().to_string(),
                existing.get_java_type().get_descriptor(),
            );
        }
        let spec = self
            .discovered
            .instance_fields
            .entry(key)
            .or_insert_with(|| {
                FieldSpec::new(name.clone(), eff_ty, false, 0x0001, byte_offset, None)
            });
        (
            spec.get_name().to_string(),
            spec.get_java_type().get_descriptor(),
        )
    }

    fn get_instance_field_type(&self, owner: &str, byte_offset: usize) -> Option<&JavaType> {
        let key = (owner.to_string(), byte_offset);
        self.discovered
            .instance_fields
            .get(&key)
            .or_else(|| self.existing_instance_fields.and_then(|m| m.get(&key)))
            .map(|s| s.get_java_type())
    }
}

type VtableSlot = (String, usize);
// Method name, declaring class and address in the image.
type VtableTarget = (String, String, u64);

struct VtableIndex {
    entries: HashMap<VtableSlot, VtableTarget>,
}

impl VtableIndex {
    fn build(meta: &SvmMetadata, jdk: &JdkSymbols) -> Self {
        let mut entries: HashMap<VtableSlot, VtableTarget> = HashMap::new();
        let mut ancestor_candidates: HashMap<VtableSlot, Vec<VtableTarget>> = HashMap::new();
        let mut ancestor_seen: HashMap<VtableSlot, HashSet<(String, String)>> = HashMap::new();

        let mut hub_by_raw: HashMap<&str, &DynamicHubInfo> =
            HashMap::with_capacity(meta.get_hubs().len());
        for hub in meta.get_hubs() {
            if !hub.is_primitive() {
                hub_by_raw.insert(hub.get_name(), hub);
            }
        }

        for hub in meta.get_hubs() {
            if hub.is_primitive() || hub.get_vtable().is_empty() {
                continue;
            }
            let h_raw = hub.get_name();
            let h_raw_internal = h_raw.replace('.', "/");
            let h_internal = sanitize_internal_name(h_raw);
            let is_direct_public = h_internal == h_raw_internal || h_raw.contains("$$Lambda/");

            let mut ancestors: Vec<String> = Vec::new();
            let mut visited_raw: HashSet<&str> = HashSet::new();
            let mut queue: Vec<&str> = vec![h_raw];
            let mut qi = 0;
            while qi < queue.len() {
                let cur = queue[qi];
                qi += 1;
                if !visited_raw.insert(cur) {
                    continue;
                }
                if cur != h_raw {
                    let cur_raw_int = cur.replace('.', "/");
                    let cur_san = sanitize_internal_name(cur);
                    if cur_san == cur_raw_int || cur.contains("$$Lambda/") {
                        ancestors.push(cur_san);
                    }
                }
                if let Some(ch) = hub_by_raw.get(cur) {
                    if let Some(sup) = ch.get_super_name() {
                        queue.push(sup);
                    }
                    for iface in ch.get_interfaces() {
                        queue.push(iface.as_str());
                    }
                }
            }

            for (slot, &fn_va) in hub.get_vtable().iter().enumerate() {
                let Some(cm) = meta.get_code_info().find_method_at(fn_va) else {
                    continue;
                };
                if cm.get_class_name().starts_with("com.oracle.svm.") {
                    continue;
                }
                let mname = cm.get_method_name().to_string();
                let raw_sample_owner = cm.get_class_name().replace('.', "/");
                if is_direct_public {
                    entries.insert(
                        (h_internal.clone(), slot),
                        (mname.clone(), raw_sample_owner.clone(), fn_va),
                    );
                }
                for anc in &ancestors {
                    if anc == "java/lang/Object" && slot >= 5 {
                        continue;
                    }
                    let key = (anc.clone(), slot);
                    let seen = ancestor_seen.entry(key.clone()).or_default();
                    if seen.len() < 32 && seen.insert((mname.clone(), raw_sample_owner.clone())) {
                        ancestor_candidates.entry(key).or_default().push((
                            mname.clone(),
                            raw_sample_owner.clone(),
                            fn_va,
                        ));
                    }
                }
            }
        }

        for (key, cands) in ancestor_candidates {
            if entries.contains_key(&key) || cands.is_empty() {
                continue;
            }
            let first_name = &cands[0].0;
            if cands.iter().all(|(n, _, _)| n == first_name) {
                entries.insert(key, cands.into_iter().next().unwrap());
                continue;
            }
            let (ref anc, slot) = key;
            if jdk.contains_class(anc) {
                let filtered: Vec<&VtableTarget> = cands
                    .iter()
                    .filter(|(mname, sowner, _)| {
                        !sowner.contains("Headless")
                            && (jdk.has_public_method(anc, mname)
                                || (slot < 12 && jdk.has_public_method("java/lang/Object", mname)))
                    })
                    .collect();
                if let Some(first) = filtered.first()
                    && filtered.iter().all(|c| c.0 == first.0)
                {
                    entries.insert(key, (*first).clone());
                }
            }
        }

        Self { entries }
    }

    fn resolve(&self, recv_cls: &str, slot: usize) -> Option<&VtableTarget> {
        self.entries.get(&(recv_cls.to_string(), slot))
    }
}

struct M4CallContext {
    jdk: JdkSymbols,
    app_factories: HashMap<u64, (String, String)>,
    jdk_factories: HashMap<u64, (String, usize, usize)>,
    jdk_arities: HashMap<u64, (usize, usize)>,
    jdk_wrapped_calls: HashMap<u64, crate::JdkMethodSig>,
    receiver_fields: HashMap<FieldLoad, ReceiverField>,
    stack_arguments: StackArguments,
    vtable_index: VtableIndex,
    type_id_to_class: HashMap<u16, String>,
    type_check_range_to_class: HashMap<(u16, u16, u16), String>,
}

struct DirectCallEvidence {
    arg_types: HashMap<(u64, usize), Vec<JavaType>>,
    callers_of: HashMap<u64, HashSet<u64>>,
    unmodifiable_callees: HashSet<u64>,
}

pub struct ModuleLifter;

impl ModuleLifter {
    // Preserve the implementation hub for allocation recovery, even when
    // expressions and locals expose only its public interface.
    pub(crate) fn new_tlab_expr(
        hub: &str,
        ty: &JavaType,
        jdk: &JdkSymbols,
        array_length: Option<JirExpr>,
    ) -> JirExpr {
        if let Some(length) = array_length {
            let elem_type = match ty {
                JavaType::Array(e) => (**e).clone(),
                _ => JavaType::Int,
            };
            return JirExpr::NewArray {
                elem_type,
                length: Box::new(length),
            };
        }
        let raw = hub.replace('.', "/").replace("$$Lambda/", "$$Lambda_");
        JirExpr::NewObject(if jdk.needs_constructor(&raw) {
            raw
        } else {
            ty.get_internal_name()
        })
    }

    pub fn lift(
        image: &dyn BinaryImage,
        meta: &SvmMetadata,
        decoder: &dyn InstructionDecoder,
        abi: &dyn TargetAbi,
        options: &LiftOptions,
    ) -> IrResult<JirModule> {
        Self::lift_with_implementations(image, meta, decoder, abi, options, None)
    }

    fn lift_with_implementations(
        image: &dyn BinaryImage,
        meta: &SvmMetadata,
        decoder: &dyn InstructionDecoder,
        abi: &dyn TargetAbi,
        options: &LiftOptions,
        implementations: Option<(HashSet<String>, JdkSymbols)>,
    ) -> IrResult<JirModule> {
        let mut target_hubs: Vec<&DynamicHubInfo> = meta
            .get_hubs()
            .iter()
            .filter(|h| {
                !h.is_primitive()
                    && (options.get_filter().should_export(h.get_name())
                        || implementations
                            .as_ref()
                            .is_some_and(|(names, _)| names.contains(h.get_name())))
            })
            .collect();
        target_hubs.sort_by(|a, b| a.get_name().cmp(b.get_name()));

        let target_class_set: HashSet<&str> = target_hubs.iter().map(|h| h.get_name()).collect();

        let target_methods: Vec<&CompiledMethod> = meta
            .get_code_info()
            .get_methods()
            .iter()
            .filter(|m| target_class_set.contains(m.get_class_name()))
            .collect();

        let prof = std::env::var_os("G2B_PROFILE").is_some();
        let mut t_phase = std::time::Instant::now();
        let log_phase = |label: &str, t: &mut std::time::Instant| {
            if prof {
                eprintln!(
                    "[g2b-prof]   {label:<28} {:7.2}s",
                    t.elapsed().as_secs_f64()
                );
                *t = std::time::Instant::now();
            }
        };

        let discover = implementations.is_none();
        let jdk = if let Some((_, jdk)) = implementations {
            jdk
        } else {
            let target_java = options
                .get_target_java_override()
                .unwrap_or(meta.get_jdk_major_version());
            let mut jdk = JdkSymbols::load(options.ct_sym.as_deref(), target_java)?;
            jdk.link_runtime_classes(meta.get_hubs());
            if jdk.release() != target_java {
                eprintln!(
                    "[g2b] ct.sym has no Java {target_java} signatures, using Java {} APIs for this lift",
                    jdk.release()
                );
            }
            log_phase("ct.sym", &mut t_phase);
            jdk
        };

        let decoded_cfgs = ParallelRunner::par_try_map_lpt(
            &target_methods,
            |m| m.get_end_va().saturating_sub(m.get_start_va()) as usize,
            |_, &m| -> IrResult<Option<(u64, MachineCfg)>> {
                let size = m.get_end_va().saturating_sub(m.get_start_va()) as usize;
                if size == 0 {
                    return Ok(None);
                }
                let bytes = image.read_bytes_at_va(m.get_start_va(), size)?;
                let instrs = decoder.decode_block_fast(bytes, m.get_start_va())?;
                let cfg = MachineCfg::build(m, &instrs, meta, image);
                Ok(Some((m.get_start_va(), cfg)))
            },
        )?;
        let mut cfgs: HashMap<u64, MachineCfg> = HashMap::with_capacity(target_methods.len());
        for pair in decoded_cfgs.into_iter().flatten() {
            cfgs.insert(pair.0, pair.1);
        }
        log_phase("cfg_decode_build", &mut t_phase);

        let (mut m4_ctx, app_factory_methods) = Self::collect_m4_call_context(
            image,
            meta,
            decoder,
            abi,
            jdk,
            &target_class_set,
            &mut cfgs,
        );
        log_phase("m4_call_context", &mut t_phase);

        if discover {
            let mut names = m4_ctx.jdk.implementation_names(meta, cfgs.values());
            let mut pending: HashSet<_> = names.keys().cloned().collect();
            // A recovered implementation can allocate other private classes.
            // Only decode each newly discovered class once, even for cycles.
            while !pending.is_empty() {
                let mut dependencies = Vec::new();
                for m in meta.get_code_info().get_methods() {
                    if !pending.contains(m.get_class_name()) {
                        continue;
                    }
                    let size = m.get_end_va().saturating_sub(m.get_start_va()) as usize;
                    if size == 0 {
                        continue;
                    }
                    let bytes = image.read_bytes_at_va(m.get_start_va(), size)?;
                    let instrs = decoder.decode_block_fast(bytes, m.get_start_va())?;
                    dependencies.push(MachineCfg::build(m, &instrs, meta, image));
                }
                pending.clear();
                for (name, relocated) in m4_ctx.jdk.implementation_names(meta, dependencies.iter())
                {
                    if names.insert(name.clone(), relocated).is_none() {
                        pending.insert(name);
                    }
                }
            }
            if !names.is_empty() {
                let extra = names.values().cloned().collect();
                let view = meta.relocated(&names);
                drop(cfgs);
                return Self::lift_with_implementations(
                    image,
                    &view,
                    decoder,
                    abi,
                    options,
                    Some((extra, m4_ctx.jdk)),
                );
            }
        }

        let mut all_sig_methods: Vec<&CompiledMethod> =
            Vec::with_capacity(target_methods.len() + app_factory_methods.len());
        all_sig_methods.extend(target_methods.iter().copied());
        for &(m, _, _) in &app_factory_methods {
            all_sig_methods.push(m);
        }

        let exported_internal: HashSet<String> = target_hubs
            .iter()
            .map(|h| sanitize_internal_name(h.get_name()))
            .collect();
        let mut field_skeleton = FieldSkeleton::from_metadata(meta, &exported_internal);
        log_phase("field_skeleton", &mut t_phase);

        let mut signatures = SignatureResolver::resolve_with_jdk(
            &all_sig_methods,
            &cfgs,
            meta,
            abi,
            Some(&field_skeleton),
            &m4_ctx.app_factories,
            &m4_ctx.jdk,
        );
        log_phase("signature_resolve", &mut t_phase);

        let mut abstract_candidates: HashSet<String> = HashSet::new();
        for hub in &target_hubs {
            if !hub.is_interface() && (hub.get_modifiers() & 0x0400) != 0 {
                abstract_candidates.insert(sanitize_internal_name(hub.get_name()));
            }
        }

        let mut fields = DiscoveredFields::default();
        let mut seen_blobs: HashSet<String> = HashSet::new();
        let mut diagnostics = Vec::new();
        let mut methods_by_class: HashMap<String, Vec<JirMethod>> = HashMap::new();
        let mut method_sources: HashMap<u64, (&CompiledMethod, String, String)> = HashMap::new();
        let mut any_jdk_bridge = false;

        let mut pass1_jobs: Vec<(&CompiledMethod, String, String)> =
            Vec::with_capacity(target_methods.len() + app_factory_methods.len());
        for &m in &target_methods {
            let va = m.get_start_va();
            if !cfgs.contains_key(&va) || !signatures.contains_key(&va) {
                continue;
            }
            let owner_internal = sanitize_internal_name(m.get_class_name());
            let emit_name = m.get_method_name().to_string();
            method_sources.insert(va, (m, owner_internal.clone(), emit_name.clone()));
            pass1_jobs.push((m, owner_internal, emit_name));
        }
        for &(m, ref owner_internal, ref lifted_name) in &app_factory_methods {
            let va = m.get_start_va();
            if !cfgs.contains_key(&va) || !signatures.contains_key(&va) {
                continue;
            }
            method_sources.insert(va, (m, owner_internal.clone(), lifted_name.clone()));
            pass1_jobs.push((m, owner_internal.clone(), lifted_name.clone()));
        }

        let skeleton_ref = &field_skeleton;
        let pass1_results = ParallelRunner::par_try_map_lpt(
            &pass1_jobs,
            |(m, _, _)| {
                cfgs.get(&m.get_start_va())
                    .map_or(0, |c| c.get_blocks().len())
            },
            |_, (m, owner_internal, emit_name)| {
                let va = m.get_start_va();
                let cfg = &cfgs[&va];
                let sig = &signatures[&va];
                let mut local_fields = MethodFields::new(skeleton_ref, None);
                let mut local_diags = Vec::new();
                let lifted = MethodLifter::lift_method(
                    image,
                    m,
                    owner_internal,
                    emit_name,
                    cfg,
                    sig,
                    &signatures,
                    &m4_ctx,
                    meta,
                    abi,
                    options,
                    &mut local_fields,
                    &mut local_diags,
                )?;
                Ok::<_, IrError>((
                    owner_internal.clone(),
                    lifted,
                    local_fields.discovered,
                    local_diags,
                ))
            },
        )?;
        for (owner_internal, lifted, delta, local_diags) in pass1_results {
            any_jdk_bridge |= lifted.needs_jdk_bridge();
            methods_by_class
                .entry(owner_internal)
                .or_default()
                .push(lifted);
            diagnostics.extend(local_diags);
            fields.merge(delta, &mut seen_blobs);
        }
        log_phase("lift_methods_pass1", &mut t_phase);

        let mut static_by_owner: HashMap<&str, Vec<&FieldSpec>> = HashMap::new();
        for ((owner, ..), spec) in &fields.static_fields {
            static_by_owner
                .entry(owner.as_str())
                .or_default()
                .push(spec);
        }
        let mut hydrated_by_owner: HashMap<&str, Vec<&FieldSpec>> = HashMap::new();
        for ((owner, _), spec) in &fields.hydrated_fields {
            hydrated_by_owner
                .entry(owner.as_str())
                .or_default()
                .push(spec);
        }
        let mut instance_by_owner: HashMap<&str, Vec<&FieldSpec>> = HashMap::new();
        for ((owner, _), spec) in &fields.instance_fields {
            instance_by_owner
                .entry(owner.as_str())
                .or_default()
                .push(spec);
        }

        let mut classes = Vec::new();
        for hub in target_hubs {
            let dot_name = hub.get_name();
            let internal_name = sanitize_internal_name(dot_name);
            let mut super_name = hub
                .get_super_name()
                .map(sanitize_internal_name)
                .unwrap_or_else(|| "java/lang/Object".to_string());
            if super_name == "java/lang/Enum" {
                super_name = "java/lang/Object".to_string();
            }
            let interfaces: Vec<String> = hub
                .get_interfaces()
                .iter()
                .map(|s| sanitize_internal_name(s))
                .collect();
            let class_methods = methods_by_class.remove(&internal_name).unwrap_or_default();

            let mut class_fields: Vec<FieldSpec> = Vec::new();
            let mut used_static_names: HashSet<String> = HashSet::new();
            if hub.get_super_name() == Some("java.lang.Enum")
                && !hub.get_enum_constants().is_empty()
            {
                let enum_ty = JavaType::Object(internal_name.clone());
                for ec in hub.get_enum_constants() {
                    let ename = ec.get_name();
                    if !ename.is_empty() && used_static_names.insert(ename.to_string()) {
                        let graph = HeapGraphReader::read_object(meta, ec.get_heap_offset());
                        class_fields.push(FieldSpec::new(
                            ename.to_string(),
                            enum_ty.clone(),
                            true,
                            0x0019,
                            ec.get_heap_offset(),
                            Some(StaticInitValue::Hydrated(graph)),
                        ));
                    }
                }
            }
            if let Some(specs) = static_by_owner.get(internal_name.as_str()) {
                for spec in specs {
                    if used_static_names.insert(spec.get_name().to_string()) {
                        class_fields.push((*spec).clone());
                    }
                }
            }
            if let Some(specs) = hydrated_by_owner.get(internal_name.as_str()) {
                for spec in specs {
                    if used_static_names.insert(spec.get_name().to_string()) {
                        class_fields.push((*spec).clone());
                    }
                }
            }
            let is_interface = hub.is_interface();
            if !is_interface && let Some(specs) = instance_by_owner.get(internal_name.as_str()) {
                for spec in specs {
                    class_fields.push((*spec).clone());
                }
            }

            let raw_mods = (hub.get_modifiers() as u16) & 0x0631;
            let access_flags = if is_interface {
                0x0601
            } else {
                (raw_mods & !0x0410) | 0x0021
            };

            classes.push(JirClass::new(
                internal_name,
                super_name,
                interfaces,
                hub.get_source_file_name().map(|s| s.to_string()),
                access_flags,
                class_fields,
                class_methods,
            ));
        }
        log_phase("build_classes", &mut t_phase);

        let mut vtable_vas: HashSet<u64> = HashSet::new();
        for hub in meta.get_hubs() {
            for &fn_va in hub.get_vtable() {
                vtable_vas.insert(fn_va);
            }
        }

        m4_ctx.stack_arguments.observe(&fields.receiver_uses);

        // A field stored by a method in the last batch can supply the
        // missing type for a forwarded argument. Only revisit those chains
        // after the normal signature and field refinements have finished.
        const REFINEMENT_ROUNDS: usize = 3;
        for relift_round in 0..=REFINEMENT_ROUNDS {
            let forwarding_only = relift_round == REFINEMENT_ROUNDS;
            if forwarding_only && m4_ctx.stack_arguments.pending_fields.is_empty() {
                break;
            }
            let pass_fr = if forwarding_only {
                FieldResolvePass::preview_references(&mut classes, meta, &field_skeleton)
            } else {
                CfgSimplifyPass::run(&mut classes);
                log_phase(&format!("relift[{relift_round}].simplify"), &mut t_phase);
                JirOptimizePass::run_with_jdk(&mut classes, &m4_ctx.jdk);
                log_phase(&format!("relift[{relift_round}].opt"), &mut t_phase);
                FieldResolvePass::run(
                    &mut classes,
                    Some(meta),
                    &field_skeleton,
                    &fields.prim_evidence,
                )
            };
            log_phase(
                &format!("relift[{relift_round}].field_resolve"),
                &mut t_phase,
            );

            let mut newly_refined_field_keys: HashSet<(String, String)> = HashSet::new();
            for (key @ (canon_owner, off), (fname, ref_ty)) in pass_fr.get_resolved_ref_fields() {
                if forwarding_only && !m4_ctx.stack_arguments.pending_fields.contains(key) {
                    continue;
                }
                if field_skeleton.get_seeded_ref_field(canon_owner, *off) != Some(ref_ty) {
                    field_skeleton.set_seeded_ref_field(canon_owner.clone(), *off, ref_ty.clone());
                    if !forwarding_only {
                        newly_refined_field_keys.insert((canon_owner.clone(), fname.clone()));
                    }
                }
            }

            m4_ctx
                .stack_arguments
                .output_stores
                .extend(fields.output_stores.drain());
            let evidence = Self::direct_call_evidence(&classes, &signatures);
            let calls = receiver_fields::DirectCalls {
                cfgs: &cfgs,
                abi,
                callers: &evidence.callers_of,
                methods: &method_sources,
                vtable: &vtable_vas,
                unmodifiable: &evidence.unmodifiable_callees,
                skeleton: &field_skeleton,
            };
            let mut methods_to_relift = if forwarding_only {
                HashSet::new()
            } else {
                Self::refine_direct_callee_signatures(
                    &calls,
                    &evidence.arg_types,
                    &mut signatures,
                    &mut m4_ctx.stack_arguments,
                )
            };
            m4_ctx.stack_arguments.resolve_forwarded(
                &calls,
                &mut signatures,
                &mut methods_to_relift,
            );

            if relift_round == 0 {
                methods_to_relift.extend(receiver_fields::resolve(
                    &fields.receiver_uses,
                    pass_fr.get_resolved_ref_fields(),
                    &field_skeleton,
                    &mut m4_ctx.receiver_fields,
                ));
            }
            if newly_refined_field_keys.is_empty() && methods_to_relift.is_empty() {
                break;
            }

            let mut relift_jobs: Vec<(usize, usize, u64)> = Vec::new();
            for (ci, cls) in classes.iter().enumerate() {
                for (mi, m) in cls.get_methods().iter().enumerate() {
                    let va = m.get_source_va();
                    if va == 0 {
                        continue;
                    }
                    if !signatures.contains_key(&va) || !method_sources.contains_key(&va) {
                        continue;
                    }
                    let Some(cfg) = cfgs.get(&va) else {
                        continue;
                    };
                    if methods_to_relift.contains(&va)
                        || (Self::method_reads_any_field(m, &newly_refined_field_keys)
                            && Self::cfg_has_indirect_or_chained_load(cfg))
                    {
                        relift_jobs.push((ci, mi, va));
                    }
                }
            }
            let relifted_count = relift_jobs.len();

            if relifted_count == 0 {
                log_phase(&format!("relift[{relift_round}].relift(0)"), &mut t_phase);
                break;
            }

            let skel_ref = &field_skeleton;
            let inst_snap = &fields.instance_fields;
            let relifted_results = ParallelRunner::par_try_map_lpt(
                &relift_jobs,
                |(_, _, va)| cfgs.get(va).map_or(0, |c| c.get_blocks().len()),
                |_, &(ci, mi, va)| {
                    let cfg = &cfgs[&va];
                    let sig = &signatures[&va];
                    let &(cm, ref owner_internal, ref emit_name) = &method_sources[&va];
                    let mut local_fields = MethodFields::new(skel_ref, Some(inst_snap));
                    let mut local_diags = Vec::new();
                    let relifted = MethodLifter::lift_method(
                        image,
                        cm,
                        owner_internal,
                        emit_name,
                        cfg,
                        sig,
                        &signatures,
                        &m4_ctx,
                        meta,
                        abi,
                        options,
                        &mut local_fields,
                        &mut local_diags,
                    )?;
                    Ok::<_, IrError>((ci, mi, relifted, local_fields.discovered, local_diags))
                },
            )?;

            for (ci, mi, relifted, delta, local_diags) in relifted_results {
                // A previously typed stack store can disappear on re-lift.
                // Replace the method's observations, including that absence.
                let cfg = &cfgs[&relifted.get_source_va()];
                for ins in cfg.get_blocks().iter().flat_map(|b| &b.instructions) {
                    if matches!(ins.get_operands(), [Operand::Mem(_), ..]) {
                        m4_ctx
                            .stack_arguments
                            .output_stores
                            .remove(&ins.get_address());
                    }
                }
                any_jdk_bridge |= relifted.needs_jdk_bridge();
                classes[ci].get_methods_mut()[mi] = relifted;
                diagnostics.extend(local_diags);
                fields.merge(delta, &mut seen_blobs);
            }
            log_phase(
                &format!("relift[{relift_round}].relift({relifted_count})"),
                &mut t_phase,
            );

            let mut r_static_by_owner: HashMap<&str, Vec<&FieldSpec>> = HashMap::new();
            for ((owner, ..), spec) in &fields.static_fields {
                r_static_by_owner
                    .entry(owner.as_str())
                    .or_default()
                    .push(spec);
            }
            let mut r_hydrated_by_owner: HashMap<&str, Vec<&FieldSpec>> = HashMap::new();
            for ((owner, _), spec) in &fields.hydrated_fields {
                r_hydrated_by_owner
                    .entry(owner.as_str())
                    .or_default()
                    .push(spec);
            }
            let mut r_instance_by_owner: HashMap<&str, Vec<(usize, &FieldSpec)>> = HashMap::new();
            for ((owner, off), spec) in &fields.instance_fields {
                r_instance_by_owner
                    .entry(owner.as_str())
                    .or_default()
                    .push((*off, spec));
            }

            for cls in classes.iter_mut() {
                let cname = cls.get_internal_name().to_string();
                let is_interface = (cls.get_access_flags() & 0x0200) != 0;
                let mut existing_static: HashSet<String> = cls
                    .get_fields()
                    .iter()
                    .filter(|f| f.is_static())
                    .map(|f| f.get_name().to_string())
                    .collect();
                let mut existing_inst_offs: HashSet<usize> = cls
                    .get_fields()
                    .iter()
                    .filter(|f| !f.is_static())
                    .map(|f| f.get_svm_offset())
                    .collect();
                if let Some(specs) = r_static_by_owner.get(cname.as_str()) {
                    for spec in specs {
                        if existing_static.insert(spec.get_name().to_string()) {
                            cls.get_fields_mut().push((*spec).clone());
                        }
                    }
                }
                if let Some(specs) = r_hydrated_by_owner.get(cname.as_str()) {
                    for spec in specs {
                        if existing_static.insert(spec.get_name().to_string()) {
                            cls.get_fields_mut().push((*spec).clone());
                        }
                    }
                }
                if !is_interface && let Some(specs) = r_instance_by_owner.get(cname.as_str()) {
                    for &(off, spec) in specs {
                        if existing_inst_offs.insert(off) {
                            cls.get_fields_mut().push(spec.clone());
                        }
                    }
                }
            }
        }

        LambdaDesugarPass::run(&mut classes);
        Self::synthesize_interface_methods(&mut classes);
        let synth_virtual = Self::synthesize_missing_virtual_methods(&mut classes);
        log_phase("lambda_and_synth", &mut t_phase);
        CfgSimplifyPass::run(&mut classes);
        log_phase("post.simplify1", &mut t_phase);
        JirOptimizePass::run_with_jdk(&mut classes, &m4_ctx.jdk);
        log_phase("post.opt1", &mut t_phase);
        FieldResolvePass::run(
            &mut classes,
            Some(meta),
            &field_skeleton,
            &fields.prim_evidence,
        );
        log_phase("post.field_resolve", &mut t_phase);
        JirOptimizePass::run_with_jdk(&mut classes, &m4_ctx.jdk);
        log_phase("post.opt2", &mut t_phase);
        CfgSimplifyPass::run(&mut classes);
        log_phase("post.simplify2", &mut t_phase);
        StackifyPass::run_with_skeleton(&mut classes, &field_skeleton);
        log_phase("post.stackify1", &mut t_phase);
        for method in classes.iter_mut().flat_map(|c| c.get_methods_mut()) {
            JirOptimizePass::recover_wrapper_factories(method, &m4_ctx.jdk);
        }
        let unresolved = JirOptimizePass::recover_allocations(
            &mut classes,
            &m4_ctx.jdk,
            &field_skeleton,
            Some(crate::opt::NativeAllocations {
                cfgs: &cfgs,
                image,
                meta,
            }),
        );
        if options.is_strict()
            && let Some(issue) = unresolved.first()
        {
            return Err(IrError::StrictLift {
                method: issue.get_method().into(),
                va: issue.get_va(),
                reason: issue.get_message().into(),
            });
        }
        diagnostics.extend(unresolved);
        log_phase("post.allocations", &mut t_phase);
        CfgSimplifyPass::run(&mut classes);
        log_phase("post.simplify3", &mut t_phase);
        for method in classes.iter_mut().flat_map(|c| c.get_methods_mut()) {
            if let Some(cfg) = cfgs.get(&method.get_source_va()) {
                CfgSimplifyPass::recover_jvm_casts(method, cfg);
            }
        }
        StackifyPass::run_with_skeleton(&mut classes, &field_skeleton);
        log_phase("post.stackify2", &mut t_phase);
        CfgSimplifyPass::run_for_emission(&mut classes, &m4_ctx.jdk);
        log_phase("post.simplify4", &mut t_phase);
        Self::restore_safe_abstract_flags(&mut classes, &abstract_candidates);
        Self::upgrade_abstract_synthesized_methods(&mut classes, &synth_virtual);
        log_phase("post.abstract_flags", &mut t_phase);

        let mut resources: Vec<EmbeddedResource> =
            HeapGraphReader::extract_embedded_resources(meta)
                .into_iter()
                .map(|r| EmbeddedResource::new(r.get_path().to_string(), r.get_bytes().to_vec()))
                .collect();
        if !fields.blobs.is_empty() {
            any_jdk_bridge = true;
        }
        resources.extend(fields.blobs);

        let major = match options.get_target_java_override() {
            Some(java_ver) => java_ver.saturating_add(44),
            None => meta.get_classfile_major_version(),
        };

        let class_hierarchy = field_skeleton.export_class_hierarchy();

        Ok(JirModule::new(
            major,
            meta.get_main_class().map(|s| s.to_string()),
            classes,
            resources,
            any_jdk_bridge,
            diagnostics,
        )
        .with_class_hierarchy(class_hierarchy))
    }

    fn collect_m4_call_context<'a>(
        image: &dyn BinaryImage,
        meta: &'a SvmMetadata,
        decoder: &dyn InstructionDecoder,
        abi: &dyn TargetAbi,
        jdk: JdkSymbols,
        target_class_set: &HashSet<&str>,
        cfgs: &mut HashMap<u64, MachineCfg>,
    ) -> (M4CallContext, Vec<(&'a CompiledMethod, String, String)>) {
        let mut worklist: VecDeque<u64> = VecDeque::new();
        for cfg in cfgs.values() {
            Self::enqueue_call_targets(cfg, &mut worklist);
        }
        let target_simple_names: HashSet<&str> = target_class_set
            .iter()
            .filter_map(|cls| cls.rsplit(['.', '$']).next())
            .filter(|s| !s.is_empty())
            .collect();
        for m in meta.get_code_info().get_methods() {
            if m.get_class_name() == "com.oracle.svm.core.code.FactoryMethodHolder"
                && let Some(prefix) = m.get_method_name().split('_').next()
                && target_simple_names.contains(prefix)
            {
                worklist.push_back(m.get_start_va());
            }
        }

        let param_regs = abi.get_java_int_param_registers();
        let fp_regs = abi.get_java_float_param_registers();
        let mut seen: HashSet<u64> = HashSet::new();
        let mut app_factories: HashMap<u64, (String, String)> = HashMap::new();
        let mut jdk_factories: HashMap<u64, (String, usize, usize)> = HashMap::new();
        let mut jdk_arities: HashMap<u64, (usize, usize)> = HashMap::new();
        let mut jdk_wrapped_calls = HashMap::new();
        let mut app_factory_methods: Vec<(&'a CompiledMethod, String, String)> = Vec::new();

        while let Some(va) = worklist.pop_front() {
            if !seen.insert(va) || cfgs.contains_key(&va) {
                continue;
            }
            let Some(callee) = meta.get_code_info().find_method_at(va) else {
                continue;
            };
            let cls = callee.get_class_name();

            if cls == "com.oracle.svm.core.code.FactoryMethodHolder" {
                let size = callee.get_end_va().saturating_sub(va) as usize;
                if size == 0 {
                    continue;
                }
                let Ok(bytes) = image.read_bytes_at_va(va, size) else {
                    continue;
                };
                let Ok(instrs) = decoder.decode_block_fast(bytes, va) else {
                    continue;
                };
                let hub_opt = Self::detect_factory_target_hub(
                    &instrs,
                    callee.get_method_name(),
                    meta,
                    abi,
                    &jdk,
                );
                if let Some(hub) = hub_opt
                    && target_class_set.contains(hub.get_name())
                    && !hub.is_interface()
                    && !hub.is_array()
                {
                    let owner_internal = sanitize_internal_name(hub.get_name());
                    let lifted_name = format!("__g2b_factory_{}", callee.get_method_name());
                    let cfg = MachineCfg::build(callee, &instrs, meta, image);
                    Self::enqueue_call_targets(&cfg, &mut worklist);
                    cfgs.insert(va, cfg);
                    app_factories.insert(va, (owner_internal.clone(), lifted_name.clone()));
                    app_factory_methods.push((callee, owner_internal, lifted_name));
                    continue;
                }
                let jdk_cls_opt = hub_opt
                    .map(|h| sanitize_internal_name(h.get_name()))
                    .or_else(|| {
                        callee
                            .get_method_name()
                            .split('_')
                            .next()
                            .and_then(|simple| jdk.resolve_simple_jdk_class(simple))
                            .map(|s| s.to_string())
                    });
                if let Some(jdk_cls) = jdk_cls_opt
                    && !jdk.allocation_constructors(&jdk_cls).is_empty()
                {
                    let cfg = MachineCfg::build(callee, &instrs, meta, image);
                    let (params, _) = SignatureResolver::infer_from_callee(
                        &cfg, param_regs, fp_regs, abi, true, false,
                    );
                    let fp_cnt = params
                        .iter()
                        .filter(|p| matches!(p, JavaType::Float | JavaType::Double))
                        .count();
                    let int_cnt = params.len() - fp_cnt;
                    jdk_factories.insert(va, (jdk_cls, int_cnt, fp_cnt));
                }
                continue;
            }

            if jdk.contains_class(cls) && jdk.has_multiple_overloads(cls, callee.get_method_name())
            {
                let size = (callee.get_end_va().saturating_sub(va) as usize).min(16384);
                if size == 0 {
                    continue;
                }
                let Ok(bytes) = image.read_bytes_at_va(va, size) else {
                    continue;
                };
                let Ok(instrs) = decoder.decode_block_fast(bytes, va) else {
                    continue;
                };
                let cfg = MachineCfg::build(callee, &instrs, meta, image);
                let (params, _) = SignatureResolver::infer_from_callee(
                    &cfg, param_regs, fp_regs, abi, true, false,
                );
                let fp_cnt = params
                    .iter()
                    .filter(|p| matches!(p, JavaType::Float | JavaType::Double))
                    .count();
                let int_cnt = params.len() - fp_cnt;
                jdk_arities.insert(va, (int_cnt, fp_cnt));
                if int_cnt == 2
                    && fp_cnt == 0
                    && let Some(arg_reg) = param_regs.get(1)
                    && let Some(callees) =
                        Self::adapter_callees(cls, &cfg, &instrs, *arg_reg, meta, image, decoder)
                    && let Some(sig) =
                        jdk.wrapped_argument_overload(cls, callee.get_method_name(), &callees)
                {
                    jdk_wrapped_calls.insert(va, sig.clone());
                }
            }
        }

        let mut type_id_to_class: HashMap<u16, String> = HashMap::new();
        let mut type_check_range_to_class: HashMap<(u16, u16, u16), String> = HashMap::new();
        let heap = meta.get_heap();
        for hub in meta.get_hubs() {
            if hub.is_primitive() {
                continue;
            }
            let h_off = hub.get_heap_offset();
            let cname = sanitize_internal_name(hub.get_name());
            let is_preferred = !hub.is_interface() && target_class_set.contains(hub.get_name());
            if let Ok(tid) = heap.read_u16(h_off + 8)
                && tid != 0
            {
                let replace = match type_id_to_class.get(&tid) {
                    None => true,
                    Some(_) => is_preferred,
                };
                if replace {
                    type_id_to_class.insert(tid, cname.clone());
                }
            }
            if let (Ok(tstart), Ok(trange), Ok(tslot)) = (
                heap.read_u16(h_off + 0x3a),
                heap.read_u16(h_off + 0x3c),
                heap.read_u16(h_off + 0x3e),
            ) && trange > 0
                && tslot < 11
            {
                let slot_off = 8u16 + tslot * 2;
                let key = (slot_off, tstart, trange);
                let replace = match type_check_range_to_class.get(&key) {
                    None => true,
                    Some(existing) => {
                        let new_pub = !cname.starts_with("jdk/")
                            && !cname.starts_with("sun/")
                            && !cname.starts_with("com/oracle/svm/");
                        let old_pub = !existing.starts_with("jdk/")
                            && !existing.starts_with("sun/")
                            && !existing.starts_with("com/oracle/svm/");
                        (new_pub && !old_pub) || is_preferred
                    }
                };
                if replace {
                    type_check_range_to_class.insert(key, cname);
                }
            }
        }

        // Discovery starts from a hash map. Use image order for method emission,
        // field merging and the diagnostics collected from these factories.
        app_factory_methods.sort_unstable_by_key(|(method, ..)| method.get_start_va());
        (
            M4CallContext {
                app_factories,
                jdk_factories,
                jdk_arities,
                jdk_wrapped_calls,
                receiver_fields: HashMap::new(),
                stack_arguments: StackArguments::default(),
                vtable_index: VtableIndex::build(meta, &jdk),
                jdk,
                type_id_to_class,
                type_check_range_to_class,
            },
            app_factory_methods,
        )
    }

    fn direct_call_evidence(
        classes: &[JirClass],
        signatures: &HashMap<u64, MethodSignature>,
    ) -> DirectCallEvidence {
        let mut method_key_to_va: HashMap<(String, String, String), u64> = HashMap::new();
        for cls in classes {
            let owner = cls.get_internal_name();
            for m in cls.get_methods() {
                let va = m.get_source_va();
                if va != 0 {
                    method_key_to_va.insert(
                        (
                            owner.to_string(),
                            m.get_name().to_string(),
                            m.get_signature().get_descriptor(),
                        ),
                        va,
                    );
                }
            }
        }

        let mut arg_types: HashMap<(u64, usize), Vec<JavaType>> = HashMap::new();
        let mut callers_of: HashMap<u64, HashSet<u64>> = HashMap::new();
        let mut unmodifiable_callees: HashSet<u64> = HashSet::new();

        fn visit_expr_invokes(
            expr: &JirExpr,
            caller_va: u64,
            method_key_to_va: &HashMap<(String, String, String), u64>,
            signatures: &HashMap<u64, MethodSignature>,
            arg_types: &mut HashMap<(u64, usize), Vec<JavaType>>,
            callers_of: &mut HashMap<u64, HashSet<u64>>,
            unmodifiable_callees: &mut HashSet<u64>,
        ) {
            match expr {
                JirExpr::Invoke {
                    owner,
                    name,
                    desc,
                    args,
                    ..
                } => {
                    for a in args {
                        visit_expr_invokes(
                            a,
                            caller_va,
                            method_key_to_va,
                            signatures,
                            arg_types,
                            callers_of,
                            unmodifiable_callees,
                        );
                    }
                    if let Some(&callee_va) =
                        method_key_to_va.get(&(owner.clone(), name.clone(), desc.clone()))
                    {
                        if caller_va == 0 {
                            unmodifiable_callees.insert(callee_va);
                        } else if let Some(csig) = signatures.get(&callee_va) {
                            callers_of.entry(callee_va).or_default().insert(caller_va);
                            let base = if csig.is_static() { 0 } else { 1 };
                            for (pi, _) in csig.get_params().iter().enumerate() {
                                if let Some(arg) = args.get(base + pi) {
                                    arg_types
                                        .entry((callee_va, pi))
                                        .or_default()
                                        .push(arg.get_type());
                                }
                            }
                        }
                    }
                }
                JirExpr::LoadField { object, .. }
                | JirExpr::ArrayLength(object)
                | JirExpr::StringUtf16Bytes(object)
                | JirExpr::NewArray { length: object, .. }
                | JirExpr::InstanceOf { expr: object, .. }
                | JirExpr::CheckCast { expr: object, .. }
                | JirExpr::Unary {
                    operand: object, ..
                } => {
                    visit_expr_invokes(
                        object,
                        caller_va,
                        method_key_to_va,
                        signatures,
                        arg_types,
                        callers_of,
                        unmodifiable_callees,
                    );
                }
                JirExpr::LoadArray { array, index, .. }
                | JirExpr::LoadUtf16CharLE {
                    byte_array: array,
                    byte_index: index,
                }
                | JirExpr::Binary {
                    lhs: array,
                    rhs: index,
                    ..
                } => {
                    visit_expr_invokes(
                        array,
                        caller_va,
                        method_key_to_va,
                        signatures,
                        arg_types,
                        callers_of,
                        unmodifiable_callees,
                    );
                    visit_expr_invokes(
                        index,
                        caller_va,
                        method_key_to_va,
                        signatures,
                        arg_types,
                        callers_of,
                        unmodifiable_callees,
                    );
                }
                JirExpr::Select {
                    lhs,
                    rhs,
                    true_val,
                    false_val,
                    ..
                } => {
                    for sub in [lhs, rhs, true_val, false_val] {
                        visit_expr_invokes(
                            sub,
                            caller_va,
                            method_key_to_va,
                            signatures,
                            arg_types,
                            callers_of,
                            unmodifiable_callees,
                        );
                    }
                }
                JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                    for a in captured_args {
                        visit_expr_invokes(
                            a,
                            caller_va,
                            method_key_to_va,
                            signatures,
                            arg_types,
                            callers_of,
                            unmodifiable_callees,
                        );
                    }
                }
                _ => {}
            }
        }

        for cls in classes {
            for m in cls.get_methods() {
                let caller_va = m.get_source_va();
                for blk in m.get_blocks() {
                    for stmt in blk.get_stmts() {
                        match stmt {
                            JirStmt::Invoke {
                                owner,
                                name,
                                desc,
                                args,
                                ..
                            } => {
                                for a in args {
                                    visit_expr_invokes(
                                        a,
                                        caller_va,
                                        &method_key_to_va,
                                        signatures,
                                        &mut arg_types,
                                        &mut callers_of,
                                        &mut unmodifiable_callees,
                                    );
                                }
                                if let Some(&callee_va) = method_key_to_va.get(&(
                                    owner.clone(),
                                    name.clone(),
                                    desc.clone(),
                                )) {
                                    if caller_va == 0 {
                                        unmodifiable_callees.insert(callee_va);
                                    } else if let Some(csig) = signatures.get(&callee_va) {
                                        callers_of.entry(callee_va).or_default().insert(caller_va);
                                        let base = if csig.is_static() { 0 } else { 1 };
                                        for (pi, _) in csig.get_params().iter().enumerate() {
                                            if let Some(arg) = args.get(base + pi) {
                                                arg_types
                                                    .entry((callee_va, pi))
                                                    .or_default()
                                                    .push(arg.get_type());
                                            }
                                        }
                                    }
                                }
                            }
                            JirStmt::Assign { expr, .. }
                            | JirStmt::StoreStatic { value: expr, .. } => {
                                visit_expr_invokes(
                                    expr,
                                    caller_va,
                                    &method_key_to_va,
                                    signatures,
                                    &mut arg_types,
                                    &mut callers_of,
                                    &mut unmodifiable_callees,
                                );
                            }
                            JirStmt::StoreField { object, value, .. } => {
                                visit_expr_invokes(
                                    object,
                                    caller_va,
                                    &method_key_to_va,
                                    signatures,
                                    &mut arg_types,
                                    &mut callers_of,
                                    &mut unmodifiable_callees,
                                );
                                visit_expr_invokes(
                                    value,
                                    caller_va,
                                    &method_key_to_va,
                                    signatures,
                                    &mut arg_types,
                                    &mut callers_of,
                                    &mut unmodifiable_callees,
                                );
                            }
                            JirStmt::StoreArray {
                                array,
                                index,
                                value,
                                ..
                            } => {
                                for e in [array, index, value] {
                                    visit_expr_invokes(
                                        e,
                                        caller_va,
                                        &method_key_to_va,
                                        signatures,
                                        &mut arg_types,
                                        &mut callers_of,
                                        &mut unmodifiable_callees,
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                    match blk.get_terminator() {
                        JirTerminator::CondBranch { lhs, rhs, .. } => {
                            visit_expr_invokes(
                                lhs,
                                caller_va,
                                &method_key_to_va,
                                signatures,
                                &mut arg_types,
                                &mut callers_of,
                                &mut unmodifiable_callees,
                            );
                            visit_expr_invokes(
                                rhs,
                                caller_va,
                                &method_key_to_va,
                                signatures,
                                &mut arg_types,
                                &mut callers_of,
                                &mut unmodifiable_callees,
                            );
                        }
                        JirTerminator::TableSwitch { index: e, .. }
                        | JirTerminator::LookupSwitch { key: e, .. }
                        | JirTerminator::Return(Some(e))
                        | JirTerminator::Rethrow(e) => {
                            visit_expr_invokes(
                                e,
                                caller_va,
                                &method_key_to_va,
                                signatures,
                                &mut arg_types,
                                &mut callers_of,
                                &mut unmodifiable_callees,
                            );
                        }
                        _ => {}
                    }
                }
            }
        }

        DirectCallEvidence {
            arg_types,
            callers_of,
            unmodifiable_callees,
        }
    }

    fn refine_direct_callee_signatures(
        calls: &receiver_fields::DirectCalls<'_>,
        arg_types: &HashMap<(u64, usize), Vec<JavaType>>,
        signatures: &mut HashMap<u64, MethodSignature>,
        stack_arguments: &mut StackArguments,
    ) -> HashSet<u64> {
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        let obj_arr_ty = JavaType::Array(Box::new(obj_ty.clone()));
        let mut refined_vas: HashSet<u64> = HashSet::new();
        let mut updates: Vec<(u64, MethodSignature)> = Vec::new();

        for (&callee_va, callers) in calls.callers {
            if calls.unmodifiable.contains(&callee_va) || !calls.cfgs.contains_key(&callee_va) {
                continue;
            }
            let Some((_, _, emit_name)) = calls.methods.get(&callee_va) else {
                continue;
            };
            if emit_name == "<init>" || emit_name == "<clinit>" {
                continue;
            }
            let Some(sig) = signatures.get(&callee_va) else {
                continue;
            };
            if !sig.is_static() && calls.vtable.contains(&callee_va) {
                continue;
            }
            if callers
                .iter()
                .any(|cva| !calls.cfgs.contains_key(cva) || !calls.methods.contains_key(cva))
            {
                continue;
            }
            let mut new_params = sig.get_params().to_vec();
            let mut changed = false;
            for (pi, pty) in sig.get_params().iter().enumerate() {
                if *pty != obj_ty && *pty != obj_arr_ty {
                    continue;
                }
                let Some(obs) = arg_types.get(&(callee_va, pi)) else {
                    continue;
                };
                if obs.is_empty() || obs.iter().any(|t| !t.is_reference()) {
                    continue;
                }
                let non_null: Vec<&JavaType> =
                    obs.iter().filter(|t| **t != JavaType::Null).collect();
                if non_null.is_empty() {
                    continue;
                }
                let mut lca = non_null[0].clone();
                for t in &non_null[1..] {
                    lca = calls.skeleton.lca_type(&lca, t);
                }
                let pub_lca = calls.skeleton.to_public_accessible_type(&lca);
                if pub_lca != *pty && pub_lca != obj_ty && pub_lca != JavaType::Null {
                    if *pty == obj_arr_ty && !matches!(pub_lca, JavaType::Array(_)) {
                        continue;
                    }
                    new_params[pi] = pub_lca;
                    changed = true;
                }
            }
            changed |=
                stack_arguments.extend(callee_va, callers, calls.cfgs, calls.abi, &mut new_params);
            if changed {
                updates.push((
                    callee_va,
                    MethodSignature::new(
                        new_params,
                        sig.get_return_type().clone(),
                        sig.is_static(),
                    ),
                ));
                refined_vas.insert(callee_va);
                refined_vas.extend(callers.iter().copied());
            }
        }

        for (va, new_sig) in updates {
            signatures.insert(va, new_sig);
        }
        refined_vas
    }

    fn enqueue_call_targets(cfg: &MachineCfg, worklist: &mut VecDeque<u64>) {
        for blk in cfg.get_blocks() {
            for ins in &blk.instructions {
                if ins.get_op() == OpKind::Call
                    && let Some(Operand::BranchTarget(t)) = ins.get_operands().first()
                {
                    worklist.push_back(*t);
                }
            }
        }
    }

    // Overloads such as Throwable.printStackTrace wrap the argument in a
    // private nested object. Identify that object by the argument store and
    // follow its direct calls, without depending on a particular wrapper name.
    fn adapter_callees(
        owner: &str,
        cfg: &MachineCfg,
        instructions: &[DecodedInstruction],
        arg: RegId,
        meta: &SvmMetadata,
        image: &dyn BinaryImage,
        decoder: &dyn InstructionDecoder,
    ) -> Option<HashSet<String>> {
        let mut allocations = cfg
            .get_blocks()
            .iter()
            .filter_map(|b| b.tlab_alloc.as_ref());
        let adapter = allocations.next()?;
        if allocations.next().is_some() || !adapter.hub_name.strip_prefix(owner)?.starts_with('$') {
            return None;
        }
        let hub = meta.find_hub_by_name(&adapter.hub_name)?;
        let &[offset] = hub.get_reference_offsets() else {
            return None;
        };
        if !hub.has_decoded_reference_map()
            || !instructions.iter().any(|ins| {
                ins.get_address() >= adapter.entry_va
                    && ins.get_op() == OpKind::Mov
                    && matches!(ins.get_operands(), [Operand::Mem(mem), Operand::Reg { reg, .. }]
                    if *reg == arg && mem.get_base() == Some(adapter.dst_reg)
                    && mem.get_index().is_none() && mem.get_size_bytes() == 4
                    && mem.get_displacement() == offset as i64)
            })
        {
            return None;
        }
        let info = meta.get_code_info();
        let mut callees = HashSet::new();
        for method in info.get_methods_for_class(hub.get_name()) {
            let start = method.get_start_va();
            let size = method.get_end_va().checked_sub(start)? as usize;
            let bytes = image.read_bytes_at_va(start, size).ok()?;
            for ins in decoder.decode_block_fast(bytes, start).ok()? {
                if ins.get_op() == OpKind::Call
                    && let Some(Operand::BranchTarget(va)) = ins.get_operands().first()
                    && let Some(target) = info.find_method_at(*va)
                    && *va == target.get_start_va()
                {
                    callees.insert(target.get_class_name().replace('.', "/"));
                }
            }
        }
        Some(callees)
    }

    fn detect_factory_target_hub<'a>(
        instrs: &[DecodedInstruction],
        method_name: &str,
        meta: &'a SvmMetadata,
        abi: &dyn TargetAbi,
        jdk: &JdkSymbols,
    ) -> Option<&'a DynamicHubInfo> {
        let heap = meta.get_heap();
        let heap_reg = abi.get_heap_base_register();
        let simple_hint = method_name.split('_').next().unwrap_or("");
        let matches_simple = |hub: &DynamicHubInfo| -> bool {
            if simple_hint.is_empty() {
                return false;
            }
            let binary = hub.get_name().rsplit('.').next().unwrap_or("");
            binary == simple_hint || binary.rsplit('$').next() == Some(simple_hint)
        };

        let mut fallback_hub: Option<&'a DynamicHubInfo> = None;
        // An inlined constructor can perform calls and checks long before
        // the first store of the actual object's hub. Scan the whole factory.
        for ins in instrs {
            if ins.get_op() == OpKind::Mov
                && let [Operand::Mem(m), Operand::Imm(imm)] = ins.get_operands()
                && m.get_displacement() == 0
                && m.get_index().is_none()
                && m.get_size_bytes() == 4
                && let Some(hub_off) = heap.decode_hub_from_header(*imm as u32)
                && let Some(hub) = meta.find_hub_by_offset(hub_off)
                && !hub.is_array()
            {
                if matches_simple(hub) {
                    return Some(hub);
                }
                if fallback_hub.is_none() {
                    fallback_hub = Some(hub);
                }
            }
        }
        for ins in instrs {
            if ins.get_op() == OpKind::Lea
                && let [Operand::Reg { .. }, Operand::Mem(m)] = ins.get_operands()
                && m.get_base() == Some(heap_reg)
                && m.get_index().is_none()
                && let Some(off) =
                    (m.get_displacement() as usize).checked_sub(heap.get_start_offset())
                && let Some(hub) = meta.find_hub_by_offset(off)
                && !hub.is_array()
                && hub.get_name() != "java.lang.Class"
            {
                if matches_simple(hub) {
                    return Some(hub);
                }
                if fallback_hub.is_none() {
                    fallback_hub = Some(hub);
                }
            }
        }
        // An inlined factory can allocate helper objects before the actual
        // target. Prefer a unique public API match present in this image.
        jdk.resolve_simple_jdk_class(simple_hint)
            .filter(|name| !jdk.allocation_constructors(name).is_empty())
            .and_then(|name| meta.find_hub_by_name(&name.replace('/', ".")))
            .or(fallback_hub)
    }

    fn synthesize_interface_methods(classes: &mut [JirClass]) {
        let iface_names: HashSet<String> = classes
            .iter()
            .filter(|c| (c.get_access_flags() & 0x0200) != 0)
            .map(|c| c.get_internal_name().to_string())
            .collect();
        if iface_names.is_empty() {
            return;
        }

        let mut required: HashMap<String, BTreeMap<(String, String), MethodSignature>> =
            HashMap::new();
        for cls in classes.iter() {
            for m in cls.get_methods() {
                for blk in m.get_blocks() {
                    for stmt in blk.get_stmts() {
                        if let JirStmt::Invoke {
                            kind: InvokeKind::Interface,
                            owner,
                            name,
                            desc,
                            ..
                        } = stmt
                            && iface_names.contains(owner)
                        {
                            let sig = Self::parse_method_sig(desc, false);
                            required
                                .entry(owner.clone())
                                .or_default()
                                .insert((name.clone(), desc.clone()), sig);
                        }
                        if let JirStmt::Assign {
                            expr: JirExpr::InvokeDynamicLambda { info, .. },
                            ..
                        } = stmt
                        {
                            let owner = info.get_interface_name();
                            if iface_names.contains(owner) {
                                let sig = Self::parse_method_sig(info.get_sam_descriptor(), false);
                                required.entry(owner.to_string()).or_default().insert(
                                    (
                                        info.get_sam_name().to_string(),
                                        info.get_sam_descriptor().to_string(),
                                    ),
                                    sig,
                                );
                            }
                        }
                    }
                }
            }
        }

        for cls in classes.iter_mut() {
            if let Some(methods_needed) = required.remove(cls.get_internal_name()) {
                for ((name, desc), sig) in methods_needed {
                    let exists = cls.get_methods().iter().any(|m| {
                        m.get_name() == name && m.get_signature().get_descriptor() == desc
                    });
                    if !exists {
                        cls.get_methods_mut().push(JirMethod::new(
                            name,
                            sig,
                            0x0401,
                            0,
                            Vec::new(),
                            Vec::new(),
                            Vec::new(),
                            false,
                        ));
                    }
                }
            }
        }
    }

    fn synthesize_missing_virtual_methods(
        classes: &mut [JirClass],
    ) -> HashSet<(String, String, String)> {
        let mut synthesized: HashSet<(String, String, String)> = HashSet::new();
        let non_iface_names: HashSet<String> = classes
            .iter()
            .filter(|c| (c.get_access_flags() & 0x0200) == 0)
            .map(|c| c.get_internal_name().to_string())
            .collect();
        let super_by_name: HashMap<String, String> = classes
            .iter()
            .map(|c| {
                (
                    c.get_internal_name().to_string(),
                    c.get_super_name().to_string(),
                )
            })
            .collect();
        let mut declared: HashMap<String, HashSet<(String, String)>> = HashMap::new();
        for cls in classes.iter() {
            let set = declared
                .entry(cls.get_internal_name().to_string())
                .or_default();
            for m in cls.get_methods() {
                set.insert((m.get_name().to_string(), m.get_signature().get_descriptor()));
            }
        }

        let mut required: HashMap<String, BTreeMap<(String, String), MethodSignature>> =
            HashMap::new();
        for cls in classes.iter() {
            for m in cls.get_methods() {
                for blk in m.get_blocks() {
                    for stmt in blk.get_stmts() {
                        if let JirStmt::Invoke {
                            kind: InvokeKind::Virtual,
                            owner,
                            name,
                            desc,
                            ..
                        } = stmt
                            && non_iface_names.contains(owner)
                            && !name.starts_with("__g2b_")
                        {
                            let mut found = false;
                            let mut cur = Some(owner.as_str());
                            let mut hops = 0usize;
                            while let Some(c) = cur {
                                hops += 1;
                                if hops > 64 {
                                    break;
                                }
                                if declared
                                    .get(c)
                                    .is_some_and(|s| s.contains(&(name.clone(), desc.clone())))
                                {
                                    found = true;
                                    break;
                                }
                                cur = super_by_name.get(c).map(|s| s.as_str());
                            }
                            if !found {
                                let sig = Self::parse_method_sig(desc, false);
                                required
                                    .entry(owner.clone())
                                    .or_default()
                                    .insert((name.clone(), desc.clone()), sig);
                            }
                        }
                    }
                }
            }
        }

        for cls in classes.iter_mut() {
            let cname = cls.get_internal_name().to_string();
            if let Some(methods_needed) = required.remove(&cname) {
                let owner_ty = JavaType::Object(cname.clone());
                for ((name, desc), sig) in methods_needed {
                    let exists = cls.get_methods().iter().any(|m| {
                        m.get_name() == name && m.get_signature().get_descriptor() == desc
                    });
                    if exists {
                        continue;
                    }
                    synthesized.insert((cname.clone(), name.clone(), desc));
                    let mut locals = vec![JirLocal::new(
                        LocalId(0),
                        "this".into(),
                        owner_ty.clone(),
                        true,
                    )];
                    for (pi, pty) in sig.get_params().iter().enumerate() {
                        locals.push(JirLocal::new(
                            LocalId((pi + 1) as u32),
                            format!("p{pi}"),
                            pty.clone(),
                            true,
                        ));
                    }
                    let ret_term = match sig.get_return_type() {
                        JavaType::Void => JirTerminator::Return(None),
                        JavaType::Long => JirTerminator::Return(Some(JirExpr::ConstLong(0))),
                        JavaType::Float => JirTerminator::Return(Some(JirExpr::ConstFloat(0.0))),
                        JavaType::Double => JirTerminator::Return(Some(JirExpr::ConstDouble(0.0))),
                        t if t.is_reference() => JirTerminator::Return(Some(JirExpr::ConstNull)),
                        _ => JirTerminator::Return(Some(JirExpr::ConstInt(0))),
                    };
                    let blk = JirBlock::new(BlockId(0), 0, Vec::new(), ret_term);
                    cls.get_methods_mut().push(JirMethod::new(
                        name,
                        sig,
                        0x0001,
                        0,
                        locals,
                        vec![blk],
                        Vec::new(),
                        false,
                    ));
                }
            }
        }
        synthesized
    }

    fn upgrade_abstract_synthesized_methods(
        classes: &mut [JirClass],
        synthesized: &HashSet<(String, String, String)>,
    ) {
        if synthesized.is_empty() {
            return;
        }
        let super_by_name: HashMap<String, String> = classes
            .iter()
            .map(|c| {
                (
                    c.get_internal_name().to_string(),
                    c.get_super_name().to_string(),
                )
            })
            .collect();
        let concrete_declared: HashMap<String, HashSet<(String, String)>> = classes
            .iter()
            .map(|c| {
                let set = c
                    .get_methods()
                    .iter()
                    .filter(|m| {
                        (m.get_access_flags() & 0x0400) == 0 && !m.get_signature().is_static()
                    })
                    .map(|m| (m.get_name().to_string(), m.get_signature().get_descriptor()))
                    .collect();
                (c.get_internal_name().to_string(), set)
            })
            .collect();
        let concrete_classes: Vec<String> = classes
            .iter()
            .filter(|c| (c.get_access_flags() & 0x0600) == 0)
            .map(|c| c.get_internal_name().to_string())
            .collect();

        for cls in classes.iter_mut() {
            let flags = cls.get_access_flags();
            if (flags & 0x0400) == 0 || (flags & 0x0200) != 0 {
                continue;
            }
            let cname = cls.get_internal_name().to_string();
            let descendants: Vec<&String> = concrete_classes
                .iter()
                .filter(|sub| {
                    let mut cur = super_by_name.get(*sub).map(|s| s.as_str());
                    let mut hops = 0usize;
                    while let Some(c) = cur {
                        hops += 1;
                        if hops > 64 {
                            break;
                        }
                        if c == cname {
                            return true;
                        }
                        cur = super_by_name.get(c).map(|s| s.as_str());
                    }
                    false
                })
                .collect();
            if descendants.is_empty() {
                continue;
            }
            for m in cls.get_methods_mut() {
                let key = (
                    cname.clone(),
                    m.get_name().to_string(),
                    m.get_signature().get_descriptor(),
                );
                if !synthesized.contains(&key) {
                    continue;
                }
                let sig_key = (key.1, key.2);
                let all_impl = descendants.iter().all(|desc| {
                    let mut cur = Some(desc.as_str());
                    let mut hops = 0usize;
                    while let Some(c) = cur {
                        hops += 1;
                        if hops > 64 || c == cname {
                            break;
                        }
                        if concrete_declared
                            .get(c)
                            .is_some_and(|s| s.contains(&sig_key))
                        {
                            return true;
                        }
                        cur = super_by_name.get(c).map(|s| s.as_str());
                    }
                    false
                });
                if all_impl {
                    m.set_access_flags(0x0401);
                    m.get_blocks_mut().clear();
                    m.get_exception_handlers_mut().clear();
                }
            }
        }
    }

    fn method_reads_any_field(
        method: &JirMethod,
        target_fields: &HashSet<(String, String)>,
    ) -> bool {
        for blk in method.get_blocks() {
            for stmt in blk.get_stmts() {
                let matched = match stmt {
                    JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                        Self::expr_reads_any_field(expr, target_fields)
                    }
                    JirStmt::StoreField { object, value, .. } => {
                        Self::expr_reads_any_field(object, target_fields)
                            || Self::expr_reads_any_field(value, target_fields)
                    }
                    JirStmt::StoreArray {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        Self::expr_reads_any_field(array, target_fields)
                            || Self::expr_reads_any_field(index, target_fields)
                            || Self::expr_reads_any_field(value, target_fields)
                    }
                    JirStmt::Invoke { args, .. }
                    | JirStmt::NewInstance { args, .. }
                    | JirStmt::StringConcat { args, .. } => args
                        .iter()
                        .any(|a| Self::expr_reads_any_field(a, target_fields)),
                    JirStmt::DiagnosticStub { .. } => false,
                };
                if matched {
                    return true;
                }
            }
            let term_matched = match blk.get_terminator() {
                JirTerminator::CondBranch { lhs, rhs, .. } => {
                    Self::expr_reads_any_field(lhs, target_fields)
                        || Self::expr_reads_any_field(rhs, target_fields)
                }
                JirTerminator::Return(Some(e))
                | JirTerminator::Rethrow(e)
                | JirTerminator::TableSwitch { index: e, .. }
                | JirTerminator::LookupSwitch { key: e, .. } => {
                    Self::expr_reads_any_field(e, target_fields)
                }
                _ => false,
            };
            if term_matched {
                return true;
            }
        }
        false
    }

    fn expr_reads_any_field(expr: &JirExpr, target_fields: &HashSet<(String, String)>) -> bool {
        match expr {
            JirExpr::LoadField {
                object,
                owner,
                name,
                ..
            } => {
                target_fields.contains(&(owner.clone(), name.clone()))
                    || Self::expr_reads_any_field(object, target_fields)
            }
            JirExpr::ArrayLength(inner)
            | JirExpr::StringUtf16Bytes(inner)
            | JirExpr::NewArray { length: inner, .. }
            | JirExpr::InstanceOf { expr: inner, .. }
            | JirExpr::CheckCast { expr: inner, .. }
            | JirExpr::Unary { operand: inner, .. } => {
                Self::expr_reads_any_field(inner, target_fields)
            }
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                Self::expr_reads_any_field(array, target_fields)
                    || Self::expr_reads_any_field(index, target_fields)
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::expr_reads_any_field(lhs, target_fields)
                    || Self::expr_reads_any_field(rhs, target_fields)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::expr_reads_any_field(lhs, target_fields)
                    || Self::expr_reads_any_field(rhs, target_fields)
                    || Self::expr_reads_any_field(true_val, target_fields)
                    || Self::expr_reads_any_field(false_val, target_fields)
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => captured_args
                .iter()
                .any(|a| Self::expr_reads_any_field(a, target_fields)),
            _ => false,
        }
    }

    fn cfg_has_indirect_or_chained_load(cfg: &MachineCfg) -> bool {
        let mut heap_mem_ops = 0usize;
        for blk in cfg.get_blocks() {
            for ins in &blk.instructions {
                let ops = ins.get_operands();
                if ins.get_op() == OpKind::Call
                    && !matches!(ops.first(), Some(Operand::BranchTarget(_)))
                {
                    return true;
                }
                for op in ops {
                    if let Operand::Mem(m) = op
                        && let Some(base) = m.get_base()
                        && base != RegId::Rsp
                        && base != RegId::Rip
                        && base != RegId::R15
                    {
                        heap_mem_ops += 1;
                        if heap_mem_ops >= 2 {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn restore_safe_abstract_flags(
        classes: &mut [JirClass],
        abstract_candidates: &HashSet<String>,
    ) {
        if abstract_candidates.is_empty() {
            return;
        }
        let mut instantiated: HashSet<String> = HashSet::new();
        for cls in classes.iter() {
            for f in cls.get_fields() {
                if let Some(StaticInitValue::Hydrated(val)) = f.get_init_value() {
                    Self::collect_instantiated_heap(val, &mut instantiated);
                }
            }
            for m in cls.get_methods() {
                for blk in m.get_blocks() {
                    for stmt in blk.get_stmts() {
                        match stmt {
                            JirStmt::NewInstance {
                                class_name, args, ..
                            } => {
                                instantiated.insert(class_name.clone());
                                for a in args {
                                    Self::collect_instantiated_expr(a, &mut instantiated);
                                }
                            }
                            JirStmt::Assign { expr, .. }
                            | JirStmt::StoreStatic { value: expr, .. } => {
                                Self::collect_instantiated_expr(expr, &mut instantiated);
                            }
                            JirStmt::StoreField { object, value, .. } => {
                                Self::collect_instantiated_expr(object, &mut instantiated);
                                Self::collect_instantiated_expr(value, &mut instantiated);
                            }
                            JirStmt::StoreArray {
                                array,
                                index,
                                value,
                                ..
                            } => {
                                Self::collect_instantiated_expr(array, &mut instantiated);
                                Self::collect_instantiated_expr(index, &mut instantiated);
                                Self::collect_instantiated_expr(value, &mut instantiated);
                            }
                            JirStmt::Invoke { args, .. } | JirStmt::StringConcat { args, .. } => {
                                for a in args {
                                    Self::collect_instantiated_expr(a, &mut instantiated);
                                }
                            }
                            JirStmt::DiagnosticStub { .. } => {}
                        }
                    }
                    match blk.get_terminator() {
                        JirTerminator::CondBranch { lhs, rhs, .. } => {
                            Self::collect_instantiated_expr(lhs, &mut instantiated);
                            Self::collect_instantiated_expr(rhs, &mut instantiated);
                        }
                        JirTerminator::Return(Some(e))
                        | JirTerminator::Rethrow(e)
                        | JirTerminator::TableSwitch { index: e, .. }
                        | JirTerminator::LookupSwitch { key: e, .. } => {
                            Self::collect_instantiated_expr(e, &mut instantiated);
                        }
                        _ => {}
                    }
                }
            }
        }
        for cls in classes.iter_mut() {
            if (cls.get_access_flags() & 0x0200) == 0
                && abstract_candidates.contains(cls.get_internal_name())
                && !instantiated.contains(cls.get_internal_name())
            {
                cls.set_access_flags(cls.get_access_flags() | 0x0400);
            }
        }
    }

    fn collect_instantiated_expr(expr: &JirExpr, out: &mut HashSet<String>) {
        match expr {
            JirExpr::NewObject(cls) => {
                out.insert(cls.clone());
            }
            JirExpr::LoadField { object: inner, .. }
            | JirExpr::ArrayLength(inner)
            | JirExpr::StringUtf16Bytes(inner)
            | JirExpr::NewArray { length: inner, .. }
            | JirExpr::InstanceOf { expr: inner, .. }
            | JirExpr::CheckCast { expr: inner, .. }
            | JirExpr::Unary { operand: inner, .. } => {
                Self::collect_instantiated_expr(inner, out);
            }
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                Self::collect_instantiated_expr(array, out);
                Self::collect_instantiated_expr(index, out);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::collect_instantiated_expr(lhs, out);
                Self::collect_instantiated_expr(rhs, out);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::collect_instantiated_expr(lhs, out);
                Self::collect_instantiated_expr(rhs, out);
                Self::collect_instantiated_expr(true_val, out);
                Self::collect_instantiated_expr(false_val, out);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                for a in captured_args {
                    Self::collect_instantiated_expr(a, out);
                }
            }
            _ => {}
        }
    }

    fn collect_instantiated_heap(val: &HeapGraphValue, out: &mut HashSet<String>) {
        match val {
            HeapGraphValue::UserObject {
                class_name,
                ref_fields,
                ..
            } => {
                out.insert(sanitize_internal_name(class_name));
                for (_, fv) in ref_fields {
                    Self::collect_instantiated_heap(fv, out);
                }
            }
            HeapGraphValue::ObjectArray { elements, .. }
            | HeapGraphValue::ArrayList { elements }
            | HeapGraphValue::HashSet { elements } => {
                for e in elements {
                    Self::collect_instantiated_heap(e, out);
                }
            }
            HeapGraphValue::HashMap { entries } => {
                for (k, v) in entries {
                    Self::collect_instantiated_heap(k, out);
                    Self::collect_instantiated_heap(v, out);
                }
            }
            _ => {}
        }
    }

    fn parse_method_sig(desc: &str, is_static: bool) -> MethodSignature {
        let (params, ret) = JdkApiCatalog::parse_method_descriptor(desc);
        MethodSignature::new(params, ret, is_static)
    }
}

struct LocalPool {
    locals: Vec<JirLocal>,
    slot_map: HashMap<(MachineLoc, JavaType), LocalId>,
}

impl LocalPool {
    fn new() -> Self {
        Self {
            locals: Vec::new(),
            slot_map: HashMap::new(),
        }
    }

    fn alloc_param(&mut self, loc: MachineLoc, name: String, java_type: JavaType) -> LocalId {
        let canonical = Self::canonicalize_type(&java_type);
        let id = LocalId(self.locals.len() as u32);
        self.locals
            .push(JirLocal::new(id, name, canonical.clone(), true));
        self.slot_map.insert((loc, canonical), id);
        id
    }

    fn get_or_alloc(&mut self, loc: MachineLoc, java_type: &JavaType) -> LocalId {
        let canonical = Self::canonicalize_type(java_type);
        if let Some(&id) = self.slot_map.get(&(loc, canonical.clone())) {
            return id;
        }
        let id = LocalId(self.locals.len() as u32);
        let name = match loc {
            MachineLoc::Reg(r) => format!("r_{r:?}_{}", id.0),
            MachineLoc::Stack(off) => format!("s_0x{off:x}_{}", id.0),
        };
        self.locals
            .push(JirLocal::new(id, name, canonical.clone(), false));
        self.slot_map.insert((loc, canonical), id);
        id
    }

    fn alloc_temp(&mut self, java_type: &JavaType) -> LocalId {
        let canonical = Self::canonicalize_type(java_type);
        let id = LocalId(self.locals.len() as u32);
        self.locals
            .push(JirLocal::new(id, format!("t_{}", id.0), canonical, false));
        id
    }

    fn canonicalize_type(ty: &JavaType) -> JavaType {
        if ty.is_int_like() {
            JavaType::Int
        } else if matches!(ty, JavaType::Null | JavaType::Unknown | JavaType::Void) {
            JavaType::Object("java/lang/Object".to_string())
        } else {
            ty.clone()
        }
    }
}

type FieldTypes = HashMap<(String, usize), JavaType>;
type EnumImmediates = HashMap<u64, Option<(usize, String, String, String)>>;

#[derive(Clone, Copy)]
struct DataflowContext<'a> {
    all_sigs: &'a HashMap<u64, MethodSignature>,
    m4_ctx: &'a M4CallContext,
    meta: &'a SvmMetadata,
    abi: &'a dyn TargetAbi,
    skeleton: &'a FieldSkeleton,
    enum_imms: &'a EnumImmediates,
}

struct MethodLifter;

impl MethodLifter {
    #[allow(clippy::too_many_arguments)]
    fn lift_method(
        image: &dyn BinaryImage,
        method: &CompiledMethod,
        owner_internal: &str,
        emit_name: &str,
        cfg: &MachineCfg,
        sig: &MethodSignature,
        all_sigs: &HashMap<u64, MethodSignature>,
        m4_ctx: &M4CallContext,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        options: &LiftOptions,
        fields: &mut MethodFields<'_>,
        diagnostics: &mut Vec<LiftDiagnostic>,
    ) -> IrResult<JirMethod> {
        let num_blocks = cfg.get_blocks().len();
        let enum_imms = Self::detect_compressed_enum_imms(cfg, meta, fields.skeleton);

        let context = DataflowContext {
            all_sigs,
            m4_ctx,
            meta,
            abi,
            skeleton: fields.skeleton,
            enum_imms: &enum_imms,
        };
        // Allocate parameter locals and seed the analysis from the same
        // machine locations, including recovered non-contiguous stack slots.
        let mut pool = LocalPool::new();
        let mut entry = AbstractState::new();
        let param_regs = abi.get_java_int_param_registers();
        let fp_regs = abi.get_java_float_param_registers();
        if !sig.is_static() {
            let loc = MachineLoc::Reg(param_regs[0]);
            let ty = JavaType::Object(owner_internal.to_string());
            entry.insert(loc, AbstractVal::Ref(ty.clone()));
            pool.alloc_param(loc, "this".to_string(), ty);
        }
        let mut ints = param_regs.iter().skip(usize::from(!sig.is_static()));
        let mut floats = fp_regs.iter();
        for (i, pty) in sig.get_params().iter().enumerate() {
            let loc = m4_ctx
                .stack_arguments
                .incoming(method.get_start_va(), cfg.get_frame_alloc_bytes(), i)
                .or_else(|| {
                    let reg = if matches!(pty, JavaType::Float | JavaType::Double) {
                        floats.next()
                    } else {
                        ints.next()
                    };
                    reg.copied().map(MachineLoc::Reg)
                });
            if let Some(loc) = loc {
                entry.insert(loc, Self::java_type_to_abstract(pty));
                pool.alloc_param(loc, format!("p{i}"), pty.clone());
            }
        }
        let (block_in, block_fields_in) = Self::run_abstract_dataflow(cfg, entry, &context);

        let mut handler_block_set: HashSet<usize> = HashSet::new();
        let mut exception_handlers: Vec<JirExceptionHandler> = Vec::new();
        for blk in cfg.get_blocks() {
            for &ex_bid in &blk.exception_targets {
                handler_block_set.insert(ex_bid);
                exception_handlers.push(JirExceptionHandler::new(
                    BlockId(blk.id as u32),
                    BlockId(ex_bid as u32),
                    None,
                ));
            }
        }

        let mut jir_blocks = Vec::with_capacity(num_blocks);
        let mut extra_blocks: Vec<JirBlock> = Vec::new();
        let mut needs_jdk_bridge = false;

        for blk in cfg.get_blocks() {
            let mut state = block_in[blk.id].clone();
            let mut cur_fields = block_fields_in[blk.id].clone();
            let mut stmts: Vec<JirStmt> = Vec::new();
            let mut last_flags: Option<FlagState> = None;
            let mut terminator: Option<JirTerminator> = None;

            let catch_local = if handler_block_set.contains(&blk.id) {
                let thr_ty = JavaType::Object("java/lang/Throwable".to_string());
                let lid = pool.get_or_alloc(MachineLoc::Reg(RegId::Rax), &thr_ty);
                state.insert(MachineLoc::Reg(RegId::Rax), AbstractVal::Ref(thr_ty));
                Some(lid)
            } else {
                None
            };

            if let Some(ref alloc) = blk.tlab_alloc {
                for ins in &alloc.pre_instrs {
                    if !Self::is_ignored_svm_instruction(ins, abi) {
                        Self::lift_instruction(
                            image,
                            ins,
                            blk,
                            cfg,
                            method,
                            sig,
                            all_sigs,
                            m4_ctx,
                            meta,
                            abi,
                            options,
                            owner_internal,
                            &mut state,
                            &mut cur_fields,
                            &block_in,
                            &mut last_flags,
                            &mut pool,
                            fields,
                            diagnostics,
                            &mut stmts,
                            &mut extra_blocks,
                            num_blocks,
                            &enum_imms,
                            &mut needs_jdk_bridge,
                        )?;
                    }
                }
                // Primary and fused objects share the same allocation rules.
                // Only an array can have a length, including a zero length.
                let length =
                    |reg, imm: Option<i32>, state: &AbstractState, pool: &mut LocalPool| {
                        if let Some(r) = reg {
                            Self::read_loc_as_int(MachineLoc::Reg(r), state, pool)
                        } else {
                            JirExpr::ConstInt(imm.unwrap_or_default())
                        }
                    };
                let expr = ModuleLifter::new_tlab_expr(
                    &alloc.hub_name,
                    &alloc.java_type,
                    &m4_ctx.jdk,
                    alloc
                        .is_array
                        .then(|| length(alloc.length_reg, alloc.length_imm, &state, &mut pool)),
                );
                let dst_id = pool.get_or_alloc(MachineLoc::Reg(alloc.dst_reg), &alloc.java_type);
                stmts.push(JirStmt::Assign { dst: dst_id, expr });
                let alloc_av = if alloc.hub_name == "java.util.ArrayList$Itr" {
                    AbstractVal::ArrayListItrProxy
                } else {
                    AbstractVal::Ref(alloc.java_type.clone())
                };
                state.insert(MachineLoc::Reg(alloc.dst_reg), alloc_av);
                let emit_extra = |ea: &crate::ExtraTlabAlloc,
                                  state: &mut AbstractState,
                                  pool: &mut LocalPool,
                                  stmts: &mut Vec<JirStmt>| {
                    let extra_expr = ModuleLifter::new_tlab_expr(
                        &ea.hub_name,
                        &ea.java_type,
                        &m4_ctx.jdk,
                        ea.is_array
                            .then(|| length(ea.length_reg, ea.length_imm, state, pool)),
                    );
                    let extra_id = pool.get_or_alloc(MachineLoc::Reg(ea.dst_reg), &ea.java_type);
                    stmts.push(JirStmt::Assign {
                        dst: extra_id,
                        expr: extra_expr,
                    });
                    state.insert(
                        MachineLoc::Reg(ea.dst_reg),
                        AbstractVal::Ref(ea.java_type.clone()),
                    );
                };
                for (pidx, ins) in alloc.post_instrs.iter().enumerate() {
                    for ea in &alloc.extra_allocs {
                        if ea.post_idx == pidx {
                            emit_extra(ea, &mut state, &mut pool, &mut stmts);
                        }
                    }
                    if !Self::is_ignored_svm_instruction(ins, abi) {
                        Self::lift_instruction(
                            image,
                            ins,
                            blk,
                            cfg,
                            method,
                            sig,
                            all_sigs,
                            m4_ctx,
                            meta,
                            abi,
                            options,
                            owner_internal,
                            &mut state,
                            &mut cur_fields,
                            &block_in,
                            &mut last_flags,
                            &mut pool,
                            fields,
                            diagnostics,
                            &mut stmts,
                            &mut extra_blocks,
                            num_blocks,
                            &enum_imms,
                            &mut needs_jdk_bridge,
                        )?;
                    }
                }
                for ea in &alloc.extra_allocs {
                    if ea.post_idx >= alloc.post_instrs.len() {
                        emit_extra(ea, &mut state, &mut pool, &mut stmts);
                    }
                }
                for &(disp, sreg, ref sty) in &alloc.extra_spills {
                    let src_id = pool.get_or_alloc(MachineLoc::Reg(sreg), sty);
                    let slot = MachineLoc::Stack(disp);
                    let dst_id = pool.get_or_alloc(slot, sty);
                    stmts.push(JirStmt::Assign {
                        dst: dst_id,
                        expr: JirExpr::Local(src_id, sty.clone()),
                    });
                    state.insert(slot, AbstractVal::Ref(sty.clone()));
                }
                let cont_id = cfg
                    .get_block_by_va(alloc.continue_va)
                    .unwrap_or_else(|| blk.successors.first().copied().unwrap_or(0));
                Self::emit_edge_coercions(
                    &state,
                    &block_in[cont_id],
                    fields.skeleton,
                    &mut pool,
                    &mut stmts,
                );
                jir_blocks.push(
                    JirBlock::new(
                        BlockId(blk.id as u32),
                        blk.start_va,
                        stmts,
                        JirTerminator::Goto(BlockId(cont_id as u32)),
                    )
                    .with_exception_catch(catch_local),
                );
                continue;
            }

            if let Some(ref jt) = blk.jump_table {
                for ins in &blk.instructions {
                    if ins.get_address() >= jt.table_instr_start_va {
                        break;
                    }
                    if Self::is_ignored_svm_instruction(ins, abi) {
                        continue;
                    }
                    let term = Self::lift_instruction(
                        image,
                        ins,
                        blk,
                        cfg,
                        method,
                        sig,
                        all_sigs,
                        m4_ctx,
                        meta,
                        abi,
                        options,
                        owner_internal,
                        &mut state,
                        &mut cur_fields,
                        &block_in,
                        &mut last_flags,
                        &mut pool,
                        fields,
                        diagnostics,
                        &mut stmts,
                        &mut extra_blocks,
                        num_blocks,
                        &enum_imms,
                        &mut needs_jdk_bridge,
                    )?;
                    if let Some(t) = term {
                        terminator = Some(t);
                        break;
                    }
                }
                let final_term = match terminator {
                    Some(t) => t,
                    None => {
                        for &succ in &blk.successors {
                            Self::emit_edge_coercions(
                                &state,
                                &block_in[succ],
                                fields.skeleton,
                                &mut pool,
                                &mut stmts,
                            );
                        }
                        let default_bid = cfg
                            .get_block_by_va(jt.default_va)
                            .unwrap_or_else(|| blk.successors.last().copied().unwrap_or(0));
                        let targets: Vec<BlockId> = jt
                            .target_vas
                            .iter()
                            .map(|tva| {
                                BlockId(cfg.get_block_by_va(*tva).unwrap_or(default_bid) as u32)
                            })
                            .collect();
                        let idx_expr =
                            Self::read_loc_as_int(MachineLoc::Reg(jt.index_reg), &state, &mut pool);
                        JirTerminator::TableSwitch {
                            index: idx_expr,
                            low: jt.low,
                            high: jt.high,
                            targets,
                            default_target: BlockId(default_bid as u32),
                        }
                    }
                };
                jir_blocks.push(
                    JirBlock::new(BlockId(blk.id as u32), blk.start_va, stmts, final_term)
                        .with_exception_catch(catch_local),
                );
                continue;
            }

            let skip_last_safepoint = MachineCfg::is_safepoint_or_stack_check_branch(blk, meta);
            let wb_start = blk.write_barrier_cut;
            let instr_count = blk.instructions.len();
            let effective_end = if skip_last_safepoint {
                instr_count.saturating_sub(2)
            } else if let Some(start_idx) = wb_start {
                start_idx
            } else {
                instr_count
            };

            for ins in &blk.instructions[..effective_end] {
                if Self::is_ignored_svm_instruction(ins, abi) {
                    continue;
                }
                let term = Self::lift_instruction(
                    image,
                    ins,
                    blk,
                    cfg,
                    method,
                    sig,
                    all_sigs,
                    m4_ctx,
                    meta,
                    abi,
                    options,
                    owner_internal,
                    &mut state,
                    &mut cur_fields,
                    &block_in,
                    &mut last_flags,
                    &mut pool,
                    fields,
                    diagnostics,
                    &mut stmts,
                    &mut extra_blocks,
                    num_blocks,
                    &enum_imms,
                    &mut needs_jdk_bridge,
                )?;
                if let Some(t) = term {
                    terminator = Some(t);
                    break;
                }
            }

            let final_term = match terminator {
                Some(t) => t,
                None => {
                    if let Some(&succ) = blk.successors.first() {
                        Self::emit_edge_coercions(
                            &state,
                            &block_in[succ],
                            fields.skeleton,
                            &mut pool,
                            &mut stmts,
                        );
                        JirTerminator::Goto(BlockId(succ as u32))
                    } else if *sig.get_return_type() == JavaType::Void {
                        JirTerminator::Return(None)
                    } else {
                        let rreg = if matches!(
                            sig.get_return_type(),
                            JavaType::Float | JavaType::Double
                        ) {
                            abi.get_float_return_register()
                        } else {
                            abi.get_int_return_register()
                        };
                        let rv = Self::read_loc_with_type(
                            MachineLoc::Reg(rreg),
                            sig.get_return_type(),
                            &state,
                            &mut pool,
                        );
                        JirTerminator::Return(Some(rv))
                    }
                }
            };

            jir_blocks.push(
                JirBlock::new(BlockId(blk.id as u32), blk.start_va, stmts, final_term)
                    .with_exception_catch(catch_local),
            );
        }

        fields.trace.collect(
            cfg,
            abi,
            method.get_start_va(),
            &mut fields.discovered.receiver_uses,
        );
        jir_blocks.extend(extra_blocks);

        let access_flags = if sig.is_static() { 0x0009 } else { 0x0001 };

        Ok(JirMethod::new(
            emit_name.to_string(),
            sig.clone(),
            access_flags,
            method.get_start_va(),
            pool.locals,
            jir_blocks,
            exception_handlers,
            needs_jdk_bridge,
        ))
    }

    fn detect_compressed_enum_imms(
        cfg: &MachineCfg,
        meta: &SvmMetadata,
        skeleton: &FieldSkeleton,
    ) -> EnumImmediates {
        let mut out: EnumImmediates = HashMap::new();
        let blocks = cfg.get_blocks();
        let heap = meta.get_heap();
        let is_caller_saved = |r: RegId| -> bool {
            matches!(
                r,
                RegId::Rax
                    | RegId::Rcx
                    | RegId::Rdx
                    | RegId::R8
                    | RegId::R9
                    | RegId::R10
                    | RegId::R11
            )
        };
        let trace_store_va =
            |start_bid: usize, start_idx: usize, start_reg: RegId| -> Option<u64> {
                let mut tracked: HashSet<MachineLoc> = HashSet::new();
                tracked.insert(MachineLoc::Reg(start_reg));
                let mut cur_bid = start_bid;
                let mut cur_idx = start_idx;
                let mut hops = 0usize;
                let mut steps = 0usize;
                let mut visited_bids: HashSet<usize> = HashSet::new();
                visited_bids.insert(start_bid);

                let step_ins =
                    |next: &DecodedInstruction, tracked: &mut HashSet<MachineLoc>| -> Option<u64> {
                        let op = next.get_op();
                        let nops = next.get_operands();
                        if op == OpKind::Mov {
                            if let [
                                Operand::Mem(m),
                                Operand::Reg {
                                    reg: sr,
                                    width_bits: sw,
                                },
                            ] = nops
                            {
                                if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() {
                                    let sloc = MachineLoc::Stack(m.get_displacement());
                                    if tracked.contains(&MachineLoc::Reg(*sr)) && *sw <= 32 {
                                        tracked.insert(sloc);
                                    } else {
                                        tracked.remove(&sloc);
                                    }
                                    return None;
                                }
                                if tracked.contains(&MachineLoc::Reg(*sr))
                                    && *sw <= 32
                                    && m.get_base() != Some(RegId::Rip)
                                    && (m.get_displacement() >= 4 || m.get_index().is_some())
                                {
                                    return Some(next.get_address());
                                }
                                return None;
                            }
                            if let [
                                Operand::Reg {
                                    reg: d,
                                    width_bits: dw,
                                },
                                Operand::Mem(m),
                            ] = nops
                            {
                                if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() {
                                    let sloc = MachineLoc::Stack(m.get_displacement());
                                    if tracked.contains(&sloc) && *dw <= 32 {
                                        tracked.insert(MachineLoc::Reg(*d));
                                    } else {
                                        tracked.remove(&MachineLoc::Reg(*d));
                                    }
                                    return None;
                                }
                                tracked.remove(&MachineLoc::Reg(*d));
                                return None;
                            }
                            if let [
                                Operand::Reg {
                                    reg: d,
                                    width_bits: dw,
                                },
                                Operand::Reg { reg: s, .. },
                            ] = nops
                            {
                                if tracked.contains(&MachineLoc::Reg(*s)) && *dw <= 32 {
                                    tracked.insert(MachineLoc::Reg(*d));
                                } else {
                                    tracked.remove(&MachineLoc::Reg(*d));
                                }
                                return None;
                            }
                            if let [Operand::Mem(m), _] = nops {
                                if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() {
                                    tracked.remove(&MachineLoc::Stack(m.get_displacement()));
                                }
                                return None;
                            }
                            if let Some(Operand::Reg { reg: d, .. }) = nops.first() {
                                tracked.remove(&MachineLoc::Reg(*d));
                            }
                            return None;
                        }
                        if op == OpKind::Call {
                            tracked.retain(|loc| match loc {
                                MachineLoc::Reg(r) => !is_caller_saved(*r),
                                MachineLoc::Stack(_) => true,
                            });
                            return None;
                        }
                        if matches!(
                            op,
                            OpKind::Add
                                | OpKind::Sub
                                | OpKind::IMul
                                | OpKind::IDiv
                                | OpKind::And
                                | OpKind::Or
                                | OpKind::Xor
                                | OpKind::Shl
                                | OpKind::Shr
                                | OpKind::Sar
                                | OpKind::Cmp
                                | OpKind::Test
                        ) {
                            for o in nops {
                                if let Operand::Reg { reg, .. } = o {
                                    tracked.remove(&MachineLoc::Reg(*reg));
                                }
                            }
                            return None;
                        }
                        if let Some(Operand::Reg { reg: d, .. }) = nops.first() {
                            tracked.remove(&MachineLoc::Reg(*d));
                        }
                        None
                    };

                while steps < 96 && hops <= 8 && !tracked.is_empty() {
                    let b = &blocks[cur_bid];
                    if cur_idx == 0
                        && let Some(ref alloc) = b.tlab_alloc
                    {
                        for ains in &alloc.pre_instrs {
                            steps += 1;
                            if let Some(sva) = step_ins(ains, &mut tracked) {
                                return Some(sva);
                            }
                        }
                        tracked.remove(&MachineLoc::Reg(alloc.dst_reg));
                        for &cr in &alloc.clobbered_regs {
                            tracked.remove(&MachineLoc::Reg(cr));
                        }
                        for ea in &alloc.extra_allocs {
                            tracked.remove(&MachineLoc::Reg(ea.dst_reg));
                        }
                        for ains in &alloc.post_instrs {
                            steps += 1;
                            if let Some(sva) = step_ins(ains, &mut tracked) {
                                return Some(sva);
                            }
                        }
                        if b.successors.len() == 1 && visited_bids.insert(b.successors[0]) {
                            cur_bid = b.successors[0];
                            cur_idx = 0;
                            hops += 1;
                            continue;
                        }
                        break;
                    }
                    if cur_idx >= b.instructions.len() {
                        if b.jump_table.is_none()
                            && b.successors.len() == 1
                            && !matches!(
                                b.instructions.last().map(|i| i.get_op()),
                                Some(OpKind::Ret | OpKind::Trap)
                            )
                            && visited_bids.insert(b.successors[0])
                        {
                            cur_bid = b.successors[0];
                            cur_idx = 0;
                            hops += 1;
                            continue;
                        }
                        break;
                    }
                    let next = &b.instructions[cur_idx];
                    cur_idx += 1;
                    steps += 1;
                    if let Some(sva) = step_ins(next, &mut tracked) {
                        return Some(sva);
                    }
                }
                None
            };

        let mut enum_store_vas: HashSet<u64> = HashSet::new();
        let mut zero_candidates: Vec<(u64, usize, usize, RegId)> = Vec::new();
        for blk in blocks {
            for (idx, ins) in blk.instructions.iter().enumerate() {
                match (ins.get_op(), ins.get_operands()) {
                    (
                        OpKind::Mov,
                        [
                            Operand::Reg {
                                reg: dst,
                                width_bits,
                            },
                            Operand::Imm(imm),
                        ],
                    ) if *width_bits <= 32 => {
                        if *imm == 0 {
                            zero_candidates.push((ins.get_address(), blk.id, idx + 1, *dst));
                            continue;
                        }
                        if *imm < 0x10000 || *imm > 0x0FFF_FFFF {
                            continue;
                        }
                        let Some(obj_off) = heap.decode_compressed_ref(*imm as u32) else {
                            continue;
                        };
                        let Some((e_owner, e_name, e_desc)) =
                            skeleton.find_enum_constant_at(obj_off)
                        else {
                            continue;
                        };
                        if let Some(sva) = trace_store_va(blk.id, idx + 1, *dst) {
                            enum_store_vas.insert(sva);
                            out.insert(
                                ins.get_address(),
                                Some((obj_off, e_owner.clone(), e_name.clone(), e_desc.clone())),
                            );
                        }
                    }
                    (
                        OpKind::Xor,
                        [
                            Operand::Reg { reg: d, width_bits },
                            Operand::Reg { reg: s, .. },
                        ],
                    ) if *d == *s && *width_bits <= 32 => {
                        zero_candidates.push((ins.get_address(), blk.id, idx + 1, *d));
                    }
                    _ => {}
                }
            }
        }
        if !enum_store_vas.is_empty() {
            for (va, bid, next_idx, reg) in zero_candidates {
                if let Some(sva) = trace_store_va(bid, next_idx, reg)
                    && enum_store_vas.contains(&sva)
                {
                    out.insert(va, None);
                }
            }
        }
        out
    }

    fn run_abstract_dataflow(
        cfg: &MachineCfg,
        entry: AbstractState,
        context: &DataflowContext<'_>,
    ) -> (Vec<AbstractState>, Vec<FieldTypes>) {
        let DataflowContext {
            abi,
            meta,
            skeleton,
            ..
        } = *context;
        let blocks = cfg.get_blocks();
        let n = blocks.len();
        let mut block_in: Vec<AbstractState> = (0..n).map(|_| AbstractState::new()).collect();
        let mut block_fields_in: Vec<Option<FieldTypes>> = vec![None; n];
        let mut handler_block_set: HashSet<usize> = HashSet::new();
        for blk in blocks {
            for &ex_bid in &blk.exception_targets {
                handler_block_set.insert(ex_bid);
            }
        }
        let thr_val = AbstractVal::Ref(JavaType::Object("java/lang/Throwable".to_string()));
        for &ex_bid in &handler_block_set {
            block_in[ex_bid].insert(MachineLoc::Reg(RegId::Rax), thr_val.clone());
        }

        let mut dirty = vec![false; n];
        if n > 0 {
            dirty[0] = true;
            block_fields_in[0] = Some(HashMap::new());
            block_in[0] = entry;
        }

        let mut visited_rpo = vec![false; n];
        let mut postorder = Vec::with_capacity(n);
        if n > 0 {
            let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
            visited_rpo[0] = true;
            while let Some((u, ci)) = stack.pop() {
                let s_len = blocks[u].successors.len();
                let ex_len = blocks[u].exception_targets.len();
                if ci < s_len + ex_len {
                    stack.push((u, ci + 1));
                    let v = if ci < s_len {
                        blocks[u].successors[ci]
                    } else {
                        blocks[u].exception_targets[ci - s_len]
                    };
                    if !visited_rpo[v] {
                        visited_rpo[v] = true;
                        stack.push((v, 0));
                    }
                } else {
                    postorder.push(u);
                }
            }
            postorder.reverse();
        }
        let rpo = postorder;

        let mut rounds = 0usize;
        while rounds < 36 {
            let mut any_dirty = false;
            rounds += 1;
            for &bid in &rpo {
                if !dirty[bid] {
                    continue;
                }
                dirty[bid] = false;
                let blk = &blocks[bid];
                let mut state = block_in[bid].clone();
                let mut cur_fields = block_fields_in[bid].clone().unwrap_or_default();
                let mut pending_narrow: Option<(MachineLoc, String, bool)> = None;
                let mut last_jcc: Option<(ConditionCode, u64)> = None;

                if let Some(ref alloc) = blk.tlab_alloc {
                    for ins in &alloc.pre_instrs {
                        if !Self::is_ignored_svm_instruction(ins, abi) {
                            Self::transfer_abstract(
                                ins,
                                &mut state,
                                &mut cur_fields,
                                &mut pending_narrow,
                                &mut last_jcc,
                                context,
                            );
                        }
                    }
                    let alloc_av = if alloc.hub_name == "java.util.ArrayList$Itr" {
                        AbstractVal::ArrayListItrProxy
                    } else {
                        AbstractVal::Ref(alloc.java_type.clone())
                    };
                    state.insert(MachineLoc::Reg(alloc.dst_reg), alloc_av);
                    for &cr in &alloc.clobbered_regs {
                        if !cr.is_xmm() {
                            state.remove(&MachineLoc::Reg(cr));
                        }
                    }
                    for (pidx, ins) in alloc.post_instrs.iter().enumerate() {
                        for ea in &alloc.extra_allocs {
                            if ea.post_idx == pidx {
                                state.insert(
                                    MachineLoc::Reg(ea.dst_reg),
                                    AbstractVal::Ref(ea.java_type.clone()),
                                );
                            }
                        }
                        if !Self::is_ignored_svm_instruction(ins, abi) {
                            Self::transfer_abstract(
                                ins,
                                &mut state,
                                &mut cur_fields,
                                &mut pending_narrow,
                                &mut last_jcc,
                                context,
                            );
                        }
                    }
                    for ea in &alloc.extra_allocs {
                        if ea.post_idx >= alloc.post_instrs.len() {
                            state.insert(
                                MachineLoc::Reg(ea.dst_reg),
                                AbstractVal::Ref(ea.java_type.clone()),
                            );
                        }
                    }
                    for &(disp, _, ref sty) in &alloc.extra_spills {
                        state.insert(MachineLoc::Stack(disp), AbstractVal::Ref(sty.clone()));
                    }
                } else if let Some(ref jt) = blk.jump_table {
                    for ins in &blk.instructions {
                        if ins.get_address() >= jt.table_instr_start_va {
                            break;
                        }
                        if !Self::is_ignored_svm_instruction(ins, abi) {
                            Self::transfer_abstract(
                                ins,
                                &mut state,
                                &mut cur_fields,
                                &mut pending_narrow,
                                &mut last_jcc,
                                context,
                            );
                        }
                    }
                } else {
                    let skip_sp = MachineCfg::is_safepoint_or_stack_check_branch(blk, meta);
                    let wb_start = blk.write_barrier_cut;
                    let end = if skip_sp {
                        blk.instructions.len().saturating_sub(2)
                    } else if let Some(start_idx) = wb_start {
                        start_idx
                    } else {
                        blk.instructions.len()
                    };
                    for ins in &blk.instructions[..end] {
                        if !Self::is_ignored_svm_instruction(ins, abi) {
                            Self::transfer_abstract(
                                ins,
                                &mut state,
                                &mut cur_fields,
                                &mut pending_narrow,
                                &mut last_jcc,
                                context,
                            );
                        }
                    }
                }

                let has_fields_in = block_fields_in[bid].is_some();
                for &succ in &blk.successors {
                    let narrow_val = if let (Some((nloc, ncls, is_range)), Some((cc, target_va))) =
                        (&pending_narrow, last_jcc)
                    {
                        let is_taken = cfg.get_block_by_va(target_va) == Some(succ);
                        let is_match_edge = if *is_range {
                            (matches!(cc, ConditionCode::Below | ConditionCode::BelowEq)
                                && is_taken)
                                || (matches!(cc, ConditionCode::Above | ConditionCode::AboveEq)
                                    && !is_taken)
                        } else {
                            (cc == ConditionCode::Eq && is_taken)
                                || (cc == ConditionCode::Ne && !is_taken)
                        };
                        if is_match_edge {
                            let narrowed_ty = if ncls.starts_with('[') {
                                JavaType::from_descriptor(ncls)
                            } else {
                                JavaType::Object(ncls.clone())
                            };
                            Some((*nloc, AbstractVal::Ref(narrowed_ty)))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    let narrow_ref = narrow_val.as_ref().map(|(l, v)| (*l, v));
                    let skip_rax = handler_block_set.contains(&succ);
                    let mut succ_changed =
                        block_in[succ].join_from(&state, skip_rax, narrow_ref, skeleton);
                    if has_fields_in {
                        match &mut block_fields_in[succ] {
                            None => {
                                block_fields_in[succ] = Some(cur_fields.clone());
                                succ_changed = true;
                            }
                            Some(existing) => {
                                if !existing.is_empty() {
                                    let before = existing.len();
                                    if cur_fields.is_empty() {
                                        existing.clear();
                                    } else {
                                        existing.retain(|k, v| cur_fields.get(k) == Some(v));
                                    }
                                    if existing.len() != before {
                                        succ_changed = true;
                                    }
                                }
                            }
                        }
                    }
                    if succ_changed {
                        dirty[succ] = true;
                        any_dirty = true;
                    }
                }

                for &ex_succ in &blk.exception_targets {
                    let mut ex_changed = block_in[ex_succ].join_from(&state, true, None, skeleton);
                    if block_in[ex_succ].regs[RegId::Rax.index()].join_in_place(&thr_val, skeleton)
                    {
                        ex_changed = true;
                    }
                    if has_fields_in {
                        match &mut block_fields_in[ex_succ] {
                            None => {
                                block_fields_in[ex_succ] = Some(cur_fields.clone());
                                ex_changed = true;
                            }
                            Some(existing) => {
                                if !existing.is_empty() {
                                    let before = existing.len();
                                    if cur_fields.is_empty() {
                                        existing.clear();
                                    } else {
                                        existing.retain(|k, v| cur_fields.get(k) == Some(v));
                                    }
                                    if existing.len() != before {
                                        ex_changed = true;
                                    }
                                }
                            }
                        }
                    }
                    if ex_changed {
                        dirty[ex_succ] = true;
                        any_dirty = true;
                    }
                }
            }
            if !any_dirty {
                break;
            }
        }

        let resolved_fields_in = block_fields_in
            .into_iter()
            .map(|o| o.unwrap_or_default())
            .collect();
        (block_in, resolved_fields_in)
    }

    fn transfer_abstract(
        ins: &DecodedInstruction,
        state: &mut AbstractState,
        cur_fields: &mut FieldTypes,
        pending_narrow: &mut Option<(MachineLoc, String, bool)>,
        last_jcc: &mut Option<(ConditionCode, u64)>,
        context: &DataflowContext<'_>,
    ) {
        let DataflowContext {
            all_sigs,
            m4_ctx,
            meta,
            abi,
            skeleton,
            enum_imms,
        } = *context;
        let heap_reg = abi.get_heap_base_register();
        let ops = ins.get_operands();

        match ins.get_op() {
            OpKind::Mov => match ops {
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Reg { reg: src, .. },
                ] => {
                    let val = if *src == heap_reg {
                        AbstractVal::Null
                    } else {
                        match state.get(&MachineLoc::Reg(*src)).cloned() {
                            Some(AbstractVal::Long) if *width_bits <= 32 => AbstractVal::Int,
                            Some(v) => v,
                            None => AbstractVal::Uninit,
                        }
                    };
                    state.insert(MachineLoc::Reg(*dst), val);
                }
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Imm(_),
                ] => {
                    if let Some(entry) = enum_imms.get(&ins.get_address()) {
                        match entry {
                            Some((obj_off, e_owner, _, _)) => {
                                state.insert(
                                    MachineLoc::Reg(*dst),
                                    AbstractVal::HeapHydrated(
                                        *obj_off,
                                        JavaType::Object(e_owner.clone()),
                                    ),
                                );
                            }
                            None => {
                                state.insert(MachineLoc::Reg(*dst), AbstractVal::Null);
                            }
                        }
                    } else {
                        state.insert(
                            MachineLoc::Reg(*dst),
                            if *width_bits <= 32 {
                                AbstractVal::Int
                            } else {
                                AbstractVal::Long
                            },
                        );
                    }
                }
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Mem(m),
                ] => {
                    let mut val = Self::infer_mem_load_abstract(
                        m,
                        *width_bits,
                        state,
                        cur_fields,
                        meta,
                        abi,
                        skeleton,
                    );
                    if val == AbstractVal::Int
                        && let Some(load) = FieldLoad::from_object(ins.get_address(), m, state)
                        && let Some(field) = m4_ctx.receiver_fields.get(&load)
                    {
                        val = AbstractVal::Ref(field.ty.clone());
                    }
                    state.insert(MachineLoc::Reg(*dst), val);
                }
                [Operand::Mem(m), Operand::Reg { reg: src, .. }]
                    if m.get_base() == Some(RegId::Rsp) =>
                {
                    if let Some(val) = state.get(&MachineLoc::Reg(*src)).cloned() {
                        state.insert(MachineLoc::Stack(m.get_displacement()), val);
                    }
                }
                [Operand::Mem(m), Operand::Reg { reg: src, .. }] => {
                    Self::record_local_field_store(m, *src, state, cur_fields, abi, skeleton);
                }
                [Operand::Mem(m), Operand::Imm(_)] if m.get_base() == Some(RegId::Rsp) => {
                    state.insert(
                        MachineLoc::Stack(m.get_displacement()),
                        if m.get_size_bytes() == 8 {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                }
                _ => {}
            },
            OpKind::MovSd
            | OpKind::AddSd
            | OpKind::SubSd
            | OpKind::MulSd
            | OpKind::DivSd
            | OpKind::SqrtSd
            | OpKind::CvtSi2Sd
            | OpKind::CvtSs2Sd
            | OpKind::RoundSd => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                } else if let [Operand::Mem(m), _] = ops
                    && m.get_base() == Some(RegId::Rsp)
                {
                    state.insert(MachineLoc::Stack(m.get_displacement()), AbstractVal::Double);
                }
            }
            OpKind::MovSs
            | OpKind::AddSs
            | OpKind::SubSs
            | OpKind::MulSs
            | OpKind::DivSs
            | OpKind::SqrtSs
            | OpKind::CvtSi2Ss
            | OpKind::CvtSd2Ss
            | OpKind::RoundSs => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Float);
                } else if let [Operand::Mem(m), _] = ops
                    && m.get_base() == Some(RegId::Rsp)
                {
                    state.insert(MachineLoc::Stack(m.get_displacement()), AbstractVal::Float);
                }
            }
            OpKind::MovBits => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    _,
                ] = ops
                {
                    if dst.is_xmm() {
                        state.insert(
                            MachineLoc::Reg(*dst),
                            if *width_bits == 32 {
                                AbstractVal::Float
                            } else {
                                AbstractVal::Double
                            },
                        );
                    } else {
                        state.insert(
                            MachineLoc::Reg(*dst),
                            if *width_bits == 64 {
                                AbstractVal::Long
                            } else {
                                AbstractVal::Int
                            },
                        );
                    }
                }
            }
            OpKind::XorFp | OpKind::AndFp => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                }
            }
            OpKind::CvtTsd2Si | OpKind::CvtSd2Si | OpKind::CvtTss2Si | OpKind::CvtSs2Si => {
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                {
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if *width_bits == 64 {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                }
            }
            OpKind::MovZx => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    src,
                ] = ops
                {
                    let val = if let Operand::Mem(m) = src {
                        let av = Self::infer_mem_load_abstract(
                            m,
                            *width_bits,
                            state,
                            cur_fields,
                            meta,
                            abi,
                            skeleton,
                        );
                        if matches!(av, AbstractVal::ObjectTypeIdOf { .. }) {
                            av
                        } else {
                            AbstractVal::Int
                        }
                    } else {
                        AbstractVal::Int
                    };
                    state.insert(MachineLoc::Reg(*dst), val);
                }
            }
            OpKind::MovSx => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    _,
                ] = ops
                {
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if *width_bits == 64 {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                }
            }
            OpKind::Lea => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Mem(m),
                ] = ops
                {
                    let val = if m.get_base() == Some(heap_reg) {
                        if let Some(idx_reg) = m.get_index() {
                            if m.get_scale() == 8 && m.get_displacement() == 0 {
                                match state.get(&MachineLoc::Reg(idx_reg)).cloned() {
                                    Some(av)
                                        if av.is_ref_like()
                                            || matches!(av, AbstractVal::ObjectHubOf { .. }) =>
                                    {
                                        av
                                    }
                                    _ => AbstractVal::Ref(JavaType::Object(
                                        "java/lang/Object".to_string(),
                                    )),
                                }
                            } else {
                                AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string()))
                            }
                        } else {
                            Self::classify_heap_constant(m.get_displacement(), meta)
                        }
                    } else if m.get_index().is_none() && m.get_displacement() < 0 {
                        if let Some(base_reg) = m.get_base() {
                            if let Some(AbstractVal::ObjectTypeIdOf {
                                source_loc,
                                source_type,
                                slot_off,
                            }) = state.get(&MachineLoc::Reg(base_reg)).cloned()
                            {
                                AbstractVal::ObjectTypeIdOffset {
                                    source_loc,
                                    source_type,
                                    slot_off,
                                    base_type_id: (-m.get_displacement()) as u16,
                                }
                            } else if *width_bits <= 32 {
                                AbstractVal::Int
                            } else {
                                AbstractVal::Long
                            }
                        } else if *width_bits <= 32 {
                            AbstractVal::Int
                        } else {
                            AbstractVal::Long
                        }
                    } else if *width_bits <= 32 {
                        AbstractVal::Int
                    } else {
                        AbstractVal::Long
                    };
                    state.insert(MachineLoc::Reg(*dst), val);
                }
            }
            OpKind::Shr => {
                if let [Operand::Reg { reg: dst, .. }, Operand::Imm(5)] = ops
                    && matches!(
                        state.get(&MachineLoc::Reg(*dst)),
                        Some(AbstractVal::ObjectHubOf { .. })
                    )
                {
                    return;
                }
                if let [Operand::Reg { reg: dst, .. }, Operand::Imm(3)] = ops
                    && state
                        .get(&MachineLoc::Reg(*dst))
                        .is_some_and(|v| v.is_ref_like())
                {
                    return;
                }
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                {
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if *width_bits <= 32 {
                            AbstractVal::Int
                        } else {
                            AbstractVal::Long
                        },
                    );
                }
            }
            OpKind::Sub => {
                if let [Operand::Reg { .. }, Operand::Reg { reg: src, .. }] = ops
                    && *src == heap_reg
                {
                    return;
                }
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                    && *dst != RegId::Rsp
                {
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if *width_bits <= 32 {
                            AbstractVal::Int
                        } else {
                            AbstractVal::Long
                        },
                    );
                }
            }
            OpKind::Add
            | OpKind::Inc
            | OpKind::Dec
            | OpKind::IMul
            | OpKind::Neg
            | OpKind::Not
            | OpKind::And
            | OpKind::Or
            | OpKind::Xor
            | OpKind::Shl
            | OpKind::Sar
            | OpKind::Rol
            | OpKind::Ror
            | OpKind::PopCnt
            | OpKind::LzCnt
            | OpKind::TzCnt
            | OpKind::Bswap
            | OpKind::SetCc(_) => {
                if ins.get_op() == OpKind::Xor
                    && enum_imms.get(&ins.get_address()) == Some(&None)
                    && let Some(Operand::Reg { reg: dst, .. }) = ops.first()
                {
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Null);
                    return;
                }
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                    && *dst != RegId::Rsp
                {
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if *width_bits <= 32 {
                            AbstractVal::Int
                        } else {
                            AbstractVal::Long
                        },
                    );
                }
            }
            OpKind::CMov(_) => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Reg { reg: src, .. },
                ] = ops
                {
                    if matches!(
                        (
                            state.get(&MachineLoc::Reg(*dst)),
                            state.get(&MachineLoc::Reg(*src))
                        ),
                        (
                            Some(AbstractVal::ObjectHubOf { .. }),
                            Some(AbstractVal::Null)
                        )
                    ) {
                        return;
                    }
                    let a = state.get(&MachineLoc::Reg(*dst)).cloned().unwrap_or(
                        if *width_bits <= 32 {
                            AbstractVal::Int
                        } else {
                            AbstractVal::Long
                        },
                    );
                    let b = state.get(&MachineLoc::Reg(*src)).cloned().unwrap_or(
                        if *width_bits <= 32 {
                            AbstractVal::Int
                        } else {
                            AbstractVal::Long
                        },
                    );
                    state.insert(MachineLoc::Reg(*dst), a.join(&b, skeleton));
                }
            }
            OpKind::Cmp => {
                *pending_narrow = Self::detect_hub_cmp_narrow(ops, state, meta)
                    .map(|(loc, cls)| (loc, cls, false))
                    .or_else(|| Self::detect_type_id_range_narrow(ops, state, m4_ctx));
            }
            OpKind::Jcc(cc) => {
                if let Some(Operand::BranchTarget(t)) = ops.first() {
                    *last_jcc = Some((cc, *t));
                }
            }
            OpKind::XAdd => {
                if let [
                    _,
                    Operand::Reg {
                        reg: src,
                        width_bits,
                    },
                ] = ops
                {
                    state.insert(
                        MachineLoc::Reg(*src),
                        if *width_bits <= 32 {
                            AbstractVal::Int
                        } else {
                            AbstractVal::Long
                        },
                    );
                }
            }
            OpKind::Call => {
                let ret_reg = abi.get_int_return_register();
                let fp_ret = abi.get_float_return_register();
                match ops.first() {
                    Some(Operand::BranchTarget(target)) => {
                        if let Some(csig) = all_sigs.get(target) {
                            let rty = csig.get_return_type();
                            if matches!(rty, JavaType::Float | JavaType::Double) {
                                state.insert(
                                    MachineLoc::Reg(fp_ret),
                                    Self::java_type_to_abstract(rty),
                                );
                            } else if *rty != JavaType::Void {
                                state.insert(
                                    MachineLoc::Reg(ret_reg),
                                    Self::java_type_to_abstract(rty),
                                );
                            }
                        } else if let Some((jdk_cls, _, _)) = m4_ctx.jdk_factories.get(target) {
                            state.insert(
                                MachineLoc::Reg(ret_reg),
                                AbstractVal::Ref(JavaType::Object(jdk_cls.clone())),
                            );
                        } else if let Some(callee) = meta.get_code_info().find_method_at(*target) {
                            Self::infer_runtime_call_return(callee, *target, state, m4_ctx, abi);
                        }
                    }
                    Some(op0) => {
                        if let Some((recv_ty, slot)) = Self::extract_vtable_call_target(
                            op0,
                            state,
                            heap_reg,
                            meta.get_vtable_base_offset() as i64,
                        ) && let Some(rty) = Self::resolve_vtable_return_type(
                            &recv_ty, slot, state, all_sigs, m4_ctx, abi,
                        ) {
                            if matches!(rty, JavaType::Float | JavaType::Double) {
                                state.insert(
                                    MachineLoc::Reg(fp_ret),
                                    Self::java_type_to_abstract(&rty),
                                );
                            } else if rty != JavaType::Void {
                                state.insert(
                                    MachineLoc::Reg(ret_reg),
                                    Self::java_type_to_abstract(&rty),
                                );
                            }
                        }
                    }
                    None => {}
                }
            }
            _ => {}
        }
    }

    fn infer_runtime_call_return(
        callee: &CompiledMethod,
        target_va: u64,
        state: &mut AbstractState,
        m4_ctx: &M4CallContext,
        abi: &dyn TargetAbi,
    ) {
        let ret_reg = abi.get_int_return_register();
        let fp_ret = abi.get_float_return_register();
        let qn = callee.get_qualified_name();
        let cls = callee.get_class_name();
        let mname = callee.get_method_name();

        if qn.contains("sboutlining.") && qn.contains(".String(") {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/lang/String".to_string())),
            );
            return;
        }
        if cls == "com.oracle.svm.enterprise.core.sboutlining.concat.SubstrateStringConcatHelper"
            || cls == "java.lang.StringConcatHelper"
        {
            match mname {
                "mix" | "a" | "prepend" => {
                    state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
                }
                "newString" | "simpleConcat" | "newStringOf" | "stringOf" => {
                    state.insert(
                        MachineLoc::Reg(ret_reg),
                        AbstractVal::Ref(JavaType::Object("java/lang/String".to_string())),
                    );
                }
                "newArray" | "newArrayWithSuffix" => {
                    state.insert(
                        MachineLoc::Reg(ret_reg),
                        AbstractVal::Ref(JavaType::Array(Box::new(JavaType::Byte))),
                    );
                }
                "stringSize" => {
                    state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
                }
                _ => {}
            }
            return;
        }
        if cls.ends_with(".SVMIntrinsicStubsGen") && mname.starts_with("arrayRegionEquals") {
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return;
        }
        if qn == "com.oracle.svm.core.jdk.StringInternSupport.intern"
            || qn == "com.oracle.svm.core.jdk.StringInternSupport.doIntern"
        {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/lang/String".to_string())),
            );
            return;
        }
        if qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.ArrayList$Itr_")
            || qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.HashMap$KeyIterator_")
            || qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.HashMap$ValueIterator_")
            || qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.HashMap$EntryIterator_")
        {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/util/Iterator".to_string())),
            );
            return;
        }
        if qn == "java.lang.AbstractStringBuilder.appendNull" {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/lang/StringBuilder".to_string())),
            );
            return;
        }
        if qn == "jdk.internal.util.ArraysSupport.hugeLength"
            || qn == "java.lang.AbstractStringBuilder.newCapacity"
        {
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return;
        }
        if cls == "com.oracle.svm.core.snippets.ImplicitExceptions" && mname.starts_with("create") {
            if let Some(ex_cls) = Self::resolve_implicit_exception_class(mname) {
                state.insert(
                    MachineLoc::Reg(ret_reg),
                    AbstractVal::Ref(JavaType::Object(ex_cls.to_string())),
                );
            }
            return;
        }
        if qn == "java.util.HashMap.getNode" || qn == "java.util.HashMap$TreeNode.getTreeNode" {
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::MapValueProxy);
            return;
        }
        if qn == "java.util.HashMap.putVal"
            || qn == "java.lang.reflect.Constructor.newInstanceWithCaller"
            || qn.ends_with(".GenScavengeAllocationSupport.slowNewInstance")
        {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string())),
            );
            return;
        }
        if qn.ends_with(".GenScavengeAllocationSupport.slowNewArray") {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Array(Box::new(JavaType::Object(
                    "java/lang/Object".to_string(),
                )))),
            );
            return;
        }
        if qn == "java.util.ArrayList.grow" {
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::ArrayListElementsView);
            return;
        }
        if qn == "java.util.HashMap.resize" {
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Null);
            return;
        }
        if qn == "java.util.ArrayList.add"
            || qn == "java.lang.StringLatin1.equals"
            || qn == "java.lang.StringUTF16.equals"
            || qn == "java.lang.StringLatin1.compareTo"
            || qn == "java.lang.StringUTF16.compareTo"
            || qn == "com.oracle.svm.core.jdk.Jvm.JVM_IdentityHashCode"
            || qn
                == "com.oracle.svm.core.identityhashcode.IdentityHashCodeSupport.computeAbsentIdentityHashCode"
        {
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return;
        }
        if qn == "java.lang.StringLatin1.replace" || qn == "java.lang.StringUTF16.replace" {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/lang/String".to_string())),
            );
            return;
        }
        if qn == "com.oracle.svm.core.jdk.Jvm.JVM_CurrentTimeMillis"
            || qn == "com.oracle.svm.core.jdk.Jvm.JVM_NanoTime"
        {
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
            return;
        }
        if qn == "com.oracle.svm.core.jdk.SystemPropertiesSupport.getCurrentProperty" {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/lang/String".to_string())),
            );
            return;
        }
        if qn == "java.awt.Component.getFont_NoClientCode" {
            state.insert(
                MachineLoc::Reg(ret_reg),
                AbstractVal::Ref(JavaType::Object("java/awt/Font".to_string())),
            );
            return;
        }
        if let Some(jsig) = Self::resolve_catalog_call(callee, target_va, state, m4_ctx, abi) {
            let rty = jsig.get_return_type();
            if matches!(rty, JavaType::Float | JavaType::Double) {
                state.insert(MachineLoc::Reg(fp_ret), Self::java_type_to_abstract(rty));
            } else if *rty != JavaType::Void {
                state.insert(MachineLoc::Reg(ret_reg), Self::java_type_to_abstract(rty));
            }
        }
    }

    fn build_call_hints(
        state: &AbstractState,
        abi: &dyn TargetAbi,
    ) -> (Vec<Option<JavaType>>, Vec<Option<JavaType>>) {
        let int_hints = abi
            .get_java_int_param_registers()
            .iter()
            .map(|r| {
                state
                    .get(&MachineLoc::Reg(*r))
                    .and_then(|v| v.to_java_type())
            })
            .collect();
        let fp_hints = abi
            .get_java_float_param_registers()
            .iter()
            .map(|r| {
                state
                    .get(&MachineLoc::Reg(*r))
                    .and_then(|v| v.to_java_type())
            })
            .collect();
        (int_hints, fp_hints)
    }

    fn resolve_catalog_call(
        callee: &CompiledMethod,
        target_va: u64,
        state: &AbstractState,
        m4_ctx: &M4CallContext,
        abi: &dyn TargetAbi,
    ) -> Option<crate::JdkMethodSig> {
        let cls = callee.get_class_name();
        let mname = callee.get_method_name();
        if !m4_ctx.jdk.contains_class(cls) {
            return None;
        }
        if let Some(sig) = m4_ctx.jdk_wrapped_calls.get(&target_va) {
            return Some(sig.clone());
        }
        let (int_hints, fp_hints) = Self::build_call_hints(state, abi);
        let (raw_int, raw_fp) = match m4_ctx.jdk_arities.get(&target_va) {
            Some(&(ic, fc)) => (Some(ic), Some(fc)),
            None => (None, None),
        };
        // Native Image can inline the public println wrapper. Resolve its
        // overload in the target JDK, ignoring unused registers after the
        // receiver for an empty line.
        if matches!(cls, "java.io.PrintStream" | "java.io.PrintWriter")
            && matches!(mname, "newLine" | "writeln")
        {
            // A missing stack argument may still look like an integer. It
            // cannot provide a receiver for a newly reconstructed call.
            let recv = state.get(&MachineLoc::Reg(
                *abi.get_java_int_param_registers().first()?,
            ))?;
            if !recv.is_ref_like() || matches!(recv, AbstractVal::Null) {
                return None;
            }
            let count = usize::from(mname == "writeln");
            let sig = m4_ctx.jdk.resolve_public_call(
                cls,
                "println",
                &int_hints,
                &[],
                Some(1 + count),
                Some(0),
                Some(true),
            )?;
            return (!sig.is_static() && sig.get_params().len() == count).then_some(sig);
        }
        if mname == "<init>" {
            // A direct constructor call includes the receiver. Factory calls
            // and the constructor overload scorer only count actual arguments.
            let (receiver, args) = int_hints.split_first()?;
            let Some(JavaType::Object(name)) = receiver else {
                return None;
            };
            let declared = cls.replace('.', "/");
            if name != &declared {
                // Inlining may leave only a call to a non-public superclass
                // constructor. Retain the real argument registers if the
                // receiver has a corresponding public forwarding overload.
                if !m4_ctx.jdk.needs_constructor(name)
                    || m4_ctx.jdk.has_public_constructor(&declared)
                    || !m4_ctx.jdk.is_assignable_to(name, &declared)
                {
                    return None;
                }
                let count = args
                    .iter()
                    .take_while(|a| matches!(a,Some(t) if *t!=JavaType::Null))
                    .count();
                let sig =
                    m4_ctx
                        .jdk
                        .resolve_constructor(name, args, &fp_hints, Some(count), raw_fp)?;
                return (m4_ctx.jdk.is_concrete_class(name) && sig.get_params().len() <= count)
                    .then_some(sig);
            }
            return m4_ctx.jdk.resolve_constructor(
                cls,
                args,
                &fp_hints,
                raw_int.map(|n| n.saturating_sub(1)),
                raw_fp,
            );
        }
        m4_ctx
            .jdk
            .resolve_public_call(cls, mname, &int_hints, &fp_hints, raw_int, raw_fp, None)
    }

    fn resolve_implicit_exception_class(method_name: &str) -> Option<&'static str> {
        if method_name.contains("NullPointer") {
            Some("java/lang/NullPointerException")
        } else if method_name.contains("OutOfBounds") {
            Some("java/lang/ArrayIndexOutOfBoundsException")
        } else if method_name.contains("ClassCast") {
            Some("java/lang/ClassCastException")
        } else if method_name.contains("ArrayStore") {
            Some("java/lang/ArrayStoreException")
        } else if method_name.contains("IncompatibleClassChange") {
            Some("java/lang/IncompatibleClassChangeError")
        } else if method_name.contains("IllegalArgument") {
            Some("java/lang/IllegalArgumentException")
        } else if method_name.contains("NegativeArraySize") {
            Some("java/lang/NegativeArraySizeException")
        } else if method_name.contains("Arithmetic")
            || method_name.contains("DivisionByZero")
            || method_name.contains("IntegerOverflow")
            || method_name.contains("LongOverflow")
        {
            Some("java/lang/ArithmeticException")
        } else if method_name.contains("AssertionError") {
            Some("java/lang/AssertionError")
        } else if method_name.contains("IllegalMonitorState") {
            Some("java/lang/IllegalMonitorStateException")
        } else {
            None
        }
    }

    fn detect_hub_cmp_narrow(
        ops: &[Operand],
        state: &AbstractState,
        meta: &SvmMetadata,
    ) -> Option<(MachineLoc, String)> {
        if ops.len() != 2 {
            return None;
        }
        let check_pair = |hub_op: &Operand, target_op: &Operand| -> Option<(MachineLoc, String)> {
            let Operand::Reg { reg, .. } = hub_op else {
                return None;
            };
            let Some(AbstractVal::ObjectHubOf { source_loc, .. }) =
                state.get(&MachineLoc::Reg(*reg))
            else {
                return None;
            };
            match target_op {
                Operand::Imm(imm) => {
                    let hub = meta.find_hub_by_compressed_ref(*imm as u32)?;
                    Some((*source_loc, sanitize_internal_name(hub.get_name())))
                }
                Operand::Reg { reg: other_reg, .. } => {
                    if let Some(AbstractVal::HeapClass(cls)) =
                        state.get(&MachineLoc::Reg(*other_reg))
                    {
                        Some((*source_loc, cls.clone()))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        check_pair(&ops[0], &ops[1]).or_else(|| check_pair(&ops[1], &ops[0]))
    }

    fn detect_type_id_range_narrow(
        ops: &[Operand],
        state: &AbstractState,
        m4_ctx: &M4CallContext,
    ) -> Option<(MachineLoc, String, bool)> {
        let [Operand::Reg { reg, .. }, Operand::Imm(imm)] = ops else {
            return None;
        };
        match state.get(&MachineLoc::Reg(*reg)) {
            Some(AbstractVal::ObjectTypeIdOffset {
                source_loc,
                slot_off,
                base_type_id,
                ..
            }) if *imm > 0 && *imm <= u16::MAX as i64 => {
                let range = *imm as u16;
                let cls = m4_ctx
                    .type_check_range_to_class
                    .get(&(*slot_off, *base_type_id, range))
                    .or_else(|| {
                        range.checked_add(1).and_then(|r1| {
                            m4_ctx
                                .type_check_range_to_class
                                .get(&(*slot_off, *base_type_id, r1))
                        })
                    })
                    .or_else(|| {
                        if *slot_off == 8 {
                            m4_ctx.type_id_to_class.get(base_type_id)
                        } else {
                            None
                        }
                    })?;
                Some((*source_loc, cls.clone(), true))
            }
            Some(AbstractVal::ObjectTypeIdOf {
                source_loc,
                slot_off,
                ..
            }) if *imm > 0 && *imm <= u16::MAX as i64 => {
                let start = *imm as u16;
                let cls = m4_ctx
                    .type_check_range_to_class
                    .get(&(*slot_off, start, 1))
                    .or_else(|| {
                        if *slot_off == 8 {
                            m4_ctx.type_id_to_class.get(&start)
                        } else {
                            None
                        }
                    })?;
                Some((*source_loc, cls.clone(), false))
            }
            _ => None,
        }
    }

    fn record_local_field_store(
        m: &MemOperand,
        src_reg: RegId,
        state: &AbstractState,
        cur_fields: &mut FieldTypes,
        abi: &dyn TargetAbi,
        skeleton: &FieldSkeleton,
    ) {
        if m.get_size_bytes() != 4 {
            return;
        }
        let heap_reg = abi.get_heap_base_register();
        let (obj_reg, idx_none, disp) = if m.get_base() == Some(heap_reg) && m.get_scale() == 8 {
            (m.get_index(), true, m.get_displacement())
        } else {
            (m.get_base(), m.get_index().is_none(), m.get_displacement())
        };
        let Some(base_reg) = obj_reg else {
            return;
        };
        if !idx_none || disp < 4 {
            return;
        }
        let off = disp as usize;
        let cls = match state.get(&MachineLoc::Reg(base_reg)) {
            Some(AbstractVal::Ref(JavaType::Object(c)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Object(c))) => c,
            _ => return,
        };
        if skeleton.is_known_reference_offset(cls, off) != Some(true) {
            return;
        }
        let key = (cls.clone(), off);
        if let Some(ty) = state
            .get(&MachineLoc::Reg(src_reg))
            .and_then(|v| v.to_java_type())
            && ty.is_reference()
            && ty != JavaType::Null
            && ty != JavaType::Object("java/lang/Object".to_string())
        {
            cur_fields.insert(key, ty);
            return;
        }
        cur_fields.remove(&key);
    }

    fn infer_mem_load_abstract(
        m: &MemOperand,
        width_bits: u16,
        state: &AbstractState,
        cur_fields: &FieldTypes,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        skeleton: &FieldSkeleton,
    ) -> AbstractVal {
        let heap_reg = abi.get_heap_base_register();
        if m.get_base() == Some(RegId::Rip) {
            return if width_bits == 64 {
                AbstractVal::Long
            } else {
                AbstractVal::Int
            };
        }
        if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() {
            return state
                .get(&MachineLoc::Stack(m.get_displacement()))
                .cloned()
                .unwrap_or(AbstractVal::Uninit);
        }

        if m.get_base() == Some(heap_reg)
            && m.get_scale() == 8
            && let Some(idx_reg) = m.get_index()
            && let Some(AbstractVal::ObjectHubOf {
                source_loc,
                source_type,
            }) = state.get(&MachineLoc::Reg(idx_reg))
        {
            let d = m.get_displacement();
            if (8..0x1e).contains(&d) && (d - 8) % 2 == 0 && m.get_size_bytes() == 2 {
                return AbstractVal::ObjectTypeIdOf {
                    source_loc: *source_loc,
                    source_type: source_type.clone(),
                    slot_off: d as u16,
                };
            }
            let vtable_base = meta.get_vtable_base_offset() as i64;
            if m.get_displacement() >= vtable_base && (m.get_displacement() - vtable_base) % 8 == 0
            {
                let cur_recv_ty = state
                    .get(source_loc)
                    .and_then(|v| v.to_java_type())
                    .filter(|t| {
                        t.is_reference()
                            && *t != JavaType::Null
                            && *t != JavaType::Object("java/lang/Object".to_string())
                    })
                    .unwrap_or_else(|| source_type.clone());
                return AbstractVal::VtableTarget {
                    receiver_type: cur_recv_ty,
                    vtable_slot: ((m.get_displacement() - vtable_base) / 8) as usize,
                };
            }
        }

        let (obj_reg, disp, idx_none) = if m.get_base() == Some(heap_reg) && m.get_scale() == 8 {
            (m.get_index(), m.get_displacement(), true)
        } else {
            (m.get_base(), m.get_displacement(), m.get_index().is_none())
        };

        let Some(base_reg) = obj_reg else {
            return AbstractVal::Int;
        };
        let base_val = state.get(&MachineLoc::Reg(base_reg)).cloned();

        if disp == 0
            && idx_none
            && m.get_size_bytes() == 4
            && let Some(ref bv) = base_val
            && let Some(ty) = bv.to_java_type()
            && ty.is_reference()
        {
            return AbstractVal::ObjectHubOf {
                source_loc: MachineLoc::Reg(base_reg),
                source_type: ty,
            };
        }

        match base_val {
            Some(AbstractVal::ClassInitInfo) => AbstractVal::Int,
            Some(AbstractVal::StaticPrimBase(_)) => {
                if width_bits == 64 {
                    AbstractVal::Long
                } else {
                    AbstractVal::Int
                }
            }
            Some(AbstractVal::StaticObjBase(heap_arr_off)) => AbstractVal::Ref(
                Self::static_object_info(heap_arr_off, m, idx_none, meta, skeleton).ty,
            ),
            Some(AbstractVal::MapValueProxy) => {
                AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string()))
            }
            Some(ref av) if av.has_string_layout() => {
                if idx_none
                    && m.get_size_bytes() == 4
                    && disp == meta.get_heap().get_string_value_offset() as i64
                {
                    AbstractVal::StringBytesView
                } else {
                    AbstractVal::Int
                }
            }
            Some(AbstractVal::StringBytesView) => AbstractVal::Int,
            Some(AbstractVal::ArrayListElementsView) => {
                if disp == 4 && idx_none {
                    AbstractVal::Int
                } else {
                    AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string()))
                }
            }
            Some(AbstractVal::ArrayListItrProxy) => {
                if disp == 4 {
                    AbstractVal::ItrHasNextView
                } else {
                    AbstractVal::Int
                }
            }
            Some(AbstractVal::ItrHasNextView) => AbstractVal::Int,
            Some(AbstractVal::Ref(JavaType::Object(ref cls)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)))
                if cls == "java/util/ArrayList" =>
            {
                if disp == 8 {
                    AbstractVal::ArrayListElementsView
                } else {
                    AbstractVal::Int
                }
            }
            Some(AbstractVal::Ref(JavaType::Object(ref cls)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)))
                if cls == "java/util/concurrent/atomic/AtomicLong" =>
            {
                AbstractVal::Long
            }
            Some(AbstractVal::Ref(JavaType::Object(ref cls)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)))
                if cls == "java/util/concurrent/atomic/AtomicInteger"
                    || cls == "java/util/concurrent/atomic/AtomicBoolean" =>
            {
                AbstractVal::Int
            }
            Some(AbstractVal::Ref(JavaType::Object(ref cls)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)))
                if cls == "java/util/concurrent/atomic/AtomicReference" =>
            {
                AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string()))
            }
            Some(AbstractVal::Ref(JavaType::Object(ref cls)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)))
                if cls == "java/util/HashMap" || cls == "java/lang/Object" =>
            {
                AbstractVal::Int
            }
            Some(AbstractVal::Ref(JavaType::Array(elem)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Array(elem))) => {
                if disp == 4 && idx_none {
                    AbstractVal::Int
                } else {
                    Self::java_type_to_abstract(&elem)
                }
            }
            Some(AbstractVal::Ref(JavaType::Object(ref cls)))
            | Some(AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)))
                if idx_none && disp >= 4 =>
            {
                if disp == 4 && skeleton.is_swing_subtype(cls, SWING_EVENT_OBJECT) {
                    AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string()))
                } else if (disp == 0x150 && skeleton.is_swing_subtype(cls, SWING_JFRAME))
                    || (disp == 0x154 && skeleton.is_swing_subtype(cls, SWING_JDIALOG))
                {
                    AbstractVal::Ref(JavaType::Object("javax/swing/JRootPane".to_string()))
                } else if (disp == 0x13c && skeleton.is_swing_subtype(cls, SWING_JROOT_PANE))
                    || (disp == 0x08 && skeleton.is_swing_subtype(cls, SWING_COMPONENT))
                {
                    AbstractVal::Ref(JavaType::Object("java/awt/Container".to_string()))
                } else if disp == 0x18 && skeleton.is_swing_subtype(cls, SWING_COMPONENT) {
                    AbstractVal::Ref(JavaType::Object("java/awt/Font".to_string()))
                } else if disp == 0xf4 && skeleton.is_swing_subtype(cls, SWING_JCOMPONENT) {
                    AbstractVal::JComponentListenerListView(JavaType::Object(cls.clone()))
                } else if disp == 0xad
                    && m.get_size_bytes() == 1
                    && skeleton.is_swing_subtype(cls, SWING_COMPONENT)
                {
                    AbstractVal::Int
                } else if cls == "java/lang/Object" && !idx_none && disp >= 8 {
                    match m.get_scale() {
                        8 => AbstractVal::Long,
                        4 => AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string())),
                        _ => AbstractVal::Int,
                    }
                } else if cls == "java/awt/Dimension" && (disp == 4 || disp == 8) {
                    AbstractVal::Int
                } else if m.get_size_bytes() == 4
                    && (skeleton.is_known_reference_offset(cls, disp as usize) == Some(true)
                        || skeleton.get_seeded_ref_field(cls, disp as usize).is_some())
                {
                    let ty = cur_fields
                        .get(&(cls.clone(), disp as usize))
                        .or_else(|| skeleton.get_seeded_ref_field(cls, disp as usize))
                        .cloned()
                        .unwrap_or_else(|| JavaType::Object("java/lang/Object".to_string()));
                    AbstractVal::Ref(ty)
                } else if width_bits == 64 {
                    AbstractVal::Long
                } else {
                    AbstractVal::Int
                }
            }
            _ => {
                if width_bits == 64 {
                    AbstractVal::Long
                } else {
                    AbstractVal::Int
                }
            }
        }
    }

    fn classify_heap_constant(disp: i64, meta: &SvmMetadata) -> AbstractVal {
        let heap = meta.get_heap();
        let Some(heap_off) = (disp as usize).checked_sub(heap.get_start_offset()) else {
            return AbstractVal::Null;
        };
        if Some(heap_off) == meta.get_static_fields().get_primitive_array_offset() {
            return AbstractVal::StaticPrimBase(heap_off);
        }
        if Some(heap_off) == meta.get_static_fields().get_object_array_offset() {
            return AbstractVal::StaticObjBase(heap_off);
        }
        if let Some(s) = heap.read_java_string(heap_off) {
            return AbstractVal::HeapString(s);
        }
        if let Ok(Some(hub_off)) = heap.read_object_hub(heap_off)
            && let Some(hub) = meta.find_hub_by_offset(hub_off)
        {
            let name = hub.get_name();
            if name == "com.oracle.svm.core.classinitialization.ClassInitializationInfo" {
                return AbstractVal::ClassInitInfo;
            }
            if name == "[B" {
                return AbstractVal::StaticPrimBase(heap_off);
            }
            if name == "[Ljava.lang.Object;" {
                return AbstractVal::StaticObjBase(heap_off);
            }
            if name == "java.lang.Class"
                && let Some(target_hub) = meta.find_hub_by_offset(heap_off)
            {
                return AbstractVal::HeapClass(sanitize_internal_name(target_hub.get_name()));
            }
            let ty = JavaType::from_hub_name(name);
            return AbstractVal::HeapHydrated(heap_off, ty);
        }
        AbstractVal::Ref(JavaType::Object("java/lang/Object".to_string()))
    }

    // The local pool is keyed by (machine location, Java type). Dataflow and
    // emission must agree on this type across spills, reloads and block edges.
    fn static_object_info(
        array: usize,
        mem: &MemOperand,
        fixed_slot: bool,
        meta: &SvmMetadata,
        skeleton: &FieldSkeleton,
    ) -> StaticObjectInfo {
        let heap = meta.get_heap();
        let slot = usize::try_from(mem.get_displacement())
            .ok()
            .filter(|_| fixed_slot && mem.get_size_bytes() == 4);
        let initial = slot.and_then(|disp| heap.object_array_ref_at(array, disp));
        let candidate = initial.and_then(|obj| skeleton.system_stream_at(obj).map(|s| (obj, s)));
        let stream =
            slot.and_then(|disp| SystemStream::for_static_slot(meta, array, disp, candidate));
        let ty = stream
            .map(SystemStream::java_type)
            .or_else(|| {
                let hub = meta.find_hub_by_offset(heap.read_object_hub(initial?).ok()??)?;
                Some(skeleton.to_public_accessible_type(&JavaType::from_hub_name(hub.get_name())))
            })
            .unwrap_or_else(|| JavaType::Object("java/lang/Object".into()));
        StaticObjectInfo {
            initial,
            stream,
            ty,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_instruction(
        image: &dyn BinaryImage,
        ins: &DecodedInstruction,
        blk: &MachineBlock,
        cfg: &MachineCfg,
        method: &CompiledMethod,
        sig: &MethodSignature,
        all_sigs: &HashMap<u64, MethodSignature>,
        m4_ctx: &M4CallContext,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        options: &LiftOptions,
        owner_internal: &str,
        state: &mut AbstractState,
        cur_fields: &mut FieldTypes,
        block_in: &[AbstractState],
        last_flags: &mut Option<FlagState>,
        pool: &mut LocalPool,
        fields: &mut MethodFields<'_>,
        diagnostics: &mut Vec<LiftDiagnostic>,
        stmts: &mut Vec<JirStmt>,
        extra_blocks: &mut Vec<JirBlock>,
        base_block_count: usize,
        enum_imms: &EnumImmediates,
        needs_jdk_bridge: &mut bool,
    ) -> IrResult<Option<JirTerminator>> {
        let heap_reg = abi.get_heap_base_register();
        let ops = ins.get_operands();

        match ins.get_op() {
            OpKind::Nop => {}
            OpKind::Xchg => {
                if ops.len() == 2 && ops[0] == ops[1] {
                    return Ok(None);
                }
            }
            OpKind::Mov => match ops {
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Reg { reg: src, .. },
                ] => {
                    if *dst == RegId::Rsp {
                        return Ok(None);
                    }
                    if *src == heap_reg {
                        let ty = JavaType::Object("java/lang/Object".to_string());
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                        stmts.push(JirStmt::Assign {
                            dst: id,
                            expr: JirExpr::ConstNull,
                        });
                        state.insert(MachineLoc::Reg(*dst), AbstractVal::Null);
                    } else if let Some(av) = state.get(&MachineLoc::Reg(*src)).cloned() {
                        match av {
                            AbstractVal::StaticPrimBase(_)
                            | AbstractVal::StaticObjBase(_)
                            | AbstractVal::ClassInitInfo
                            | AbstractVal::ObjectHubOf { .. }
                            | AbstractVal::ObjectTypeIdOf { .. }
                            | AbstractVal::ObjectTypeIdOffset { .. }
                            | AbstractVal::VtableTarget { .. } => {
                                state.insert(MachineLoc::Reg(*dst), av);
                            }
                            AbstractVal::HeapString(_) | AbstractVal::HeapClass(_) => {
                                state.insert(MachineLoc::Reg(*dst), av.clone());
                                if let Some(ty) = av.to_java_type() {
                                    let expr = Self::materialize_abstract(
                                        &av,
                                        MachineLoc::Reg(*src),
                                        meta,
                                        owner_internal,
                                        pool,
                                        fields,
                                        needs_jdk_bridge,
                                    );
                                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                                    stmts.push(JirStmt::Assign { dst: id, expr });
                                }
                            }
                            AbstractVal::Long if *width_bits <= 32 => {
                                let src_expr = Self::read_loc_with_type(
                                    MachineLoc::Reg(*src),
                                    &JavaType::Long,
                                    state,
                                    pool,
                                );
                                let narrowed = JirExpr::Unary {
                                    op: UnaryOp::L2I,
                                    operand: Box::new(src_expr),
                                    java_type: JavaType::Int,
                                };
                                let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Int);
                                stmts.push(JirStmt::Assign {
                                    dst: id,
                                    expr: narrowed,
                                });
                                state.insert(MachineLoc::Reg(*dst), AbstractVal::Int);
                            }
                            _ => {
                                let ty = av.to_java_type().unwrap_or(if *width_bits <= 32 {
                                    JavaType::Int
                                } else {
                                    JavaType::Long
                                });
                                let expr = Self::read_loc_with_type(
                                    MachineLoc::Reg(*src),
                                    &ty,
                                    state,
                                    pool,
                                );
                                let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                                stmts.push(JirStmt::Assign { dst: id, expr });
                                state.insert(MachineLoc::Reg(*dst), av);
                            }
                        }
                    } else {
                        let ty = if *width_bits <= 32 {
                            JavaType::Int
                        } else {
                            JavaType::Long
                        };
                        let expr =
                            Self::read_loc_with_type(MachineLoc::Reg(*src), &ty, state, pool);
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                        stmts.push(JirStmt::Assign { dst: id, expr });
                        state.insert(
                            MachineLoc::Reg(*dst),
                            if ty == JavaType::Long {
                                AbstractVal::Long
                            } else {
                                AbstractVal::Int
                            },
                        );
                    }
                }
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Imm(imm),
                ] => {
                    if let Some(entry) = enum_imms.get(&ins.get_address()) {
                        match entry {
                            Some((obj_off, e_owner, e_name, e_desc)) => {
                                let ty = JavaType::Object(e_owner.clone());
                                let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                                stmts.push(JirStmt::Assign {
                                    dst: id,
                                    expr: JirExpr::LoadStatic {
                                        owner: e_owner.clone(),
                                        name: e_name.clone(),
                                        desc: e_desc.clone(),
                                        java_type: ty.clone(),
                                    },
                                });
                                state.insert(
                                    MachineLoc::Reg(*dst),
                                    AbstractVal::HeapHydrated(*obj_off, ty),
                                );
                            }
                            None => {
                                let ty = JavaType::Object("java/lang/Object".to_string());
                                let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                                stmts.push(JirStmt::Assign {
                                    dst: id,
                                    expr: JirExpr::ConstNull,
                                });
                                state.insert(MachineLoc::Reg(*dst), AbstractVal::Null);
                            }
                        }
                    } else {
                        let (ty, expr, av) = if *width_bits <= 32 {
                            (
                                JavaType::Int,
                                JirExpr::ConstInt(*imm as i32),
                                AbstractVal::Int,
                            )
                        } else {
                            (JavaType::Long, JirExpr::ConstLong(*imm), AbstractVal::Long)
                        };
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                        stmts.push(JirStmt::Assign { dst: id, expr });
                        state.insert(MachineLoc::Reg(*dst), av);
                    }
                }
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Mem(m),
                ] => {
                    let (mut expr_opt, mut av) = Self::lift_mem_load(
                        image,
                        m,
                        *width_bits,
                        MemSignKind::Neutral,
                        owner_internal,
                        state,
                        cur_fields,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    if matches!(expr_opt, Some(JirExpr::ConstInt(0)))
                        && let Some(load) = FieldLoad::from_object(ins.get_address(), m, state)
                    {
                        if let Some(field) = m4_ctx.receiver_fields.get(&load) {
                            expr_opt = Some(field.read(load, state, pool));
                            av = AbstractVal::Ref(field.ty.clone());
                        } else if fields.existing_instance_fields.is_none() {
                            fields.trace.loads.insert(ins.get_address(), load);
                        }
                    }
                    if let Some(expr) = expr_opt {
                        let ty = expr.get_type();
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                        stmts.push(JirStmt::Assign { dst: id, expr });
                    }
                    state.insert(MachineLoc::Reg(*dst), av);
                }
                [Operand::Mem(m), src_op] => {
                    if m.get_base() == Some(abi.get_stack_pointer_register())
                        && m.get_size_bytes() == 8
                        && m.get_index().is_none()
                        && let Operand::Reg { reg, .. } = src_op
                        && let Some(AbstractVal::Ref(JavaType::Object(class))) =
                            state.get(&MachineLoc::Reg(*reg))
                        && (class == "java/lang/Object"
                            || m4_ctx.jdk.is_assignable_to(class, "java/io/Writer")
                            || m4_ctx.jdk.is_assignable_to(class, "java/io/OutputStream"))
                    {
                        fields
                            .discovered
                            .output_stores
                            .insert(ins.get_address(), class.clone());
                    }
                    if let Operand::Reg { reg: sreg, .. } = src_op
                        && m.get_base() != Some(RegId::Rsp)
                    {
                        Self::record_local_field_store(
                            m,
                            *sreg,
                            state,
                            cur_fields,
                            abi,
                            fields.skeleton,
                        );
                    }
                    Self::lift_mem_store(
                        m,
                        *src_op,
                        owner_internal,
                        state,
                        meta,
                        &m4_ctx.jdk,
                        abi,
                        pool,
                        fields,
                        stmts,
                        needs_jdk_bridge,
                    );
                }
                _ => {}
            },
            OpKind::MovSd | OpKind::MovSs => {
                let is_double = ins.get_op() == OpKind::MovSd;
                let fp_ty = if is_double {
                    JavaType::Double
                } else {
                    JavaType::Float
                };
                let fp_av = if is_double {
                    AbstractVal::Double
                } else {
                    AbstractVal::Float
                };
                match ops {
                    [Operand::Reg { reg: dst, .. }, Operand::Mem(m)]
                        if m.get_base() != Some(RegId::Rip)
                            && m.get_base() != Some(RegId::Rsp)
                            && m.get_index().is_none()
                            && m.get_displacement() >= 4 =>
                    {
                        let expr = if let Some(base_reg) = m.get_base() {
                            match state.get(&MachineLoc::Reg(base_reg)).cloned() {
                                Some(AbstractVal::Ref(JavaType::Object(ref cls)))
                                | Some(AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)))
                                    if !cls.starts_with('[')
                                        && fields.skeleton.is_known_reference_offset(
                                            cls,
                                            m.get_displacement() as usize,
                                        ) != Some(true) =>
                                {
                                    let disp = m.get_displacement() as usize;
                                    fields.record_prim_fp(cls, disp, is_double);
                                    let (name, desc) =
                                        fields.register_instance_field(cls, disp, fp_ty.clone());
                                    let obj_expr = Self::read_loc_with_type(
                                        MachineLoc::Reg(base_reg),
                                        &JavaType::Object(cls.clone()),
                                        state,
                                        pool,
                                    );
                                    JirExpr::LoadField {
                                        object: Box::new(obj_expr),
                                        owner: cls.clone(),
                                        name,
                                        desc,
                                        java_type: fp_ty.clone(),
                                    }
                                }
                                _ => Self::read_operand_fp(
                                    image,
                                    &Operand::Mem(*m),
                                    is_double,
                                    state,
                                    pool,
                                ),
                            }
                        } else {
                            Self::read_operand_fp(image, &Operand::Mem(*m), is_double, state, pool)
                        };
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &fp_ty);
                        stmts.push(JirStmt::Assign { dst: id, expr });
                        state.insert(MachineLoc::Reg(*dst), fp_av);
                    }
                    [Operand::Reg { reg: dst, .. }, src_op] => {
                        let expr = Self::read_operand_fp(image, src_op, is_double, state, pool);
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &fp_ty);
                        stmts.push(JirStmt::Assign { dst: id, expr });
                        state.insert(MachineLoc::Reg(*dst), fp_av);
                    }
                    [Operand::Mem(m), Operand::Reg { reg: src, .. }]
                        if m.get_base() == Some(RegId::Rsp) =>
                    {
                        let expr = Self::read_loc_fp(MachineLoc::Reg(*src), is_double, state, pool);
                        let slot = MachineLoc::Stack(m.get_displacement());
                        let id = pool.get_or_alloc(slot, &fp_ty);
                        stmts.push(JirStmt::Assign { dst: id, expr });
                        state.insert(slot, fp_av);
                    }
                    [Operand::Mem(m), Operand::Reg { reg: src, .. }]
                        if m.get_base().is_some()
                            && m.get_index().is_none()
                            && m.get_displacement() >= 4 =>
                    {
                        if let Some(base_reg) = m.get_base()
                            && let Some(AbstractVal::Ref(JavaType::Object(ref cls))) =
                                state.get(&MachineLoc::Reg(base_reg)).cloned()
                        {
                            let disp = m.get_displacement() as usize;
                            if !cls.starts_with('[')
                                && fields.skeleton.is_known_reference_offset(cls, disp)
                                    != Some(true)
                            {
                                fields.record_prim_fp(cls, disp, is_double);
                                let (name, desc) =
                                    fields.register_instance_field(cls, disp, fp_ty.clone());
                                let obj_expr = Self::read_loc_with_type(
                                    MachineLoc::Reg(base_reg),
                                    &JavaType::Object(cls.clone()),
                                    state,
                                    pool,
                                );
                                let val = Self::read_loc_fp(
                                    MachineLoc::Reg(*src),
                                    is_double,
                                    state,
                                    pool,
                                );
                                stmts.push(JirStmt::StoreField {
                                    object: obj_expr,
                                    owner: cls.clone(),
                                    name,
                                    desc,
                                    value: val,
                                });
                            }
                        }
                    }
                    _ => {}
                }
            }
            OpKind::MovBits => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Reg { reg: src, .. },
                ] = ops
                {
                    if src.is_xmm() && !dst.is_xmm() {
                        if *width_bits == 64 {
                            let d = Self::read_loc_fp(MachineLoc::Reg(*src), true, state, pool);
                            let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Long);
                            stmts.push(JirStmt::Assign {
                                dst: id,
                                expr: JirExpr::Unary {
                                    op: UnaryOp::DoubleToRawLongBits,
                                    operand: Box::new(d),
                                    java_type: JavaType::Long,
                                },
                            });
                            state.insert(MachineLoc::Reg(*dst), AbstractVal::Long);
                        } else {
                            let f = Self::read_loc_fp(MachineLoc::Reg(*src), false, state, pool);
                            let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Int);
                            stmts.push(JirStmt::Assign {
                                dst: id,
                                expr: JirExpr::Unary {
                                    op: UnaryOp::FloatToRawIntBits,
                                    operand: Box::new(f),
                                    java_type: JavaType::Int,
                                },
                            });
                            state.insert(MachineLoc::Reg(*dst), AbstractVal::Int);
                        }
                    } else if dst.is_xmm() && !src.is_xmm() {
                        if *width_bits == 64 {
                            let l =
                                Self::read_loc_numeric(MachineLoc::Reg(*src), true, state, pool);
                            let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Double);
                            stmts.push(JirStmt::Assign {
                                dst: id,
                                expr: JirExpr::Unary {
                                    op: UnaryOp::LongBitsToDouble,
                                    operand: Box::new(l),
                                    java_type: JavaType::Double,
                                },
                            });
                            state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                        } else {
                            let iv =
                                Self::read_loc_numeric(MachineLoc::Reg(*src), false, state, pool);
                            let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Float);
                            stmts.push(JirStmt::Assign {
                                dst: id,
                                expr: JirExpr::Unary {
                                    op: UnaryOp::IntBitsToFloat,
                                    operand: Box::new(iv),
                                    java_type: JavaType::Float,
                                },
                            });
                            state.insert(MachineLoc::Reg(*dst), AbstractVal::Float);
                        }
                    }
                }
            }
            OpKind::XorFp => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    let is_zero = (ops.len() == 2 && ops[0] == ops[1])
                        || (ops.len() == 3 && ops[1] == ops[2]);
                    if is_zero {
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Double);
                        stmts.push(JirStmt::Assign {
                            dst: id,
                            expr: JirExpr::ConstDouble(0.0),
                        });
                        state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                    } else if ops.len() >= 2 {
                        let (l_op, r_op) = if ops.len() == 3 {
                            (&ops[1], &ops[2])
                        } else {
                            (&ops[0], &ops[1])
                        };
                        let l = Self::read_operand_fp(image, l_op, true, state, pool);
                        let r = Self::read_operand_fp(image, r_op, true, state, pool);
                        let lb = JirExpr::Unary {
                            op: UnaryOp::DoubleToRawLongBits,
                            operand: Box::new(l),
                            java_type: JavaType::Long,
                        };
                        let rb = JirExpr::Unary {
                            op: UnaryOp::DoubleToRawLongBits,
                            operand: Box::new(r),
                            java_type: JavaType::Long,
                        };
                        let xored = JirExpr::Binary {
                            op: BinaryOp::Xor,
                            lhs: Box::new(lb),
                            rhs: Box::new(rb),
                            java_type: JavaType::Long,
                        };
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Double);
                        stmts.push(JirStmt::Assign {
                            dst: id,
                            expr: JirExpr::Unary {
                                op: UnaryOp::LongBitsToDouble,
                                operand: Box::new(xored),
                                java_type: JavaType::Double,
                            },
                        });
                        state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                    }
                }
            }
            OpKind::AndFp => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first()
                    && ops.len() >= 2
                {
                    let (l_op, r_op) = if ops.len() == 3 {
                        (&ops[1], &ops[2])
                    } else {
                        (&ops[0], &ops[1])
                    };
                    let l = Self::read_operand_fp(image, l_op, true, state, pool);
                    let r = Self::read_operand_fp(image, r_op, true, state, pool);
                    let lb = JirExpr::Unary {
                        op: UnaryOp::DoubleToRawLongBits,
                        operand: Box::new(l),
                        java_type: JavaType::Long,
                    };
                    let rb = JirExpr::Unary {
                        op: UnaryOp::DoubleToRawLongBits,
                        operand: Box::new(r),
                        java_type: JavaType::Long,
                    };
                    let anded = JirExpr::Binary {
                        op: BinaryOp::And,
                        lhs: Box::new(lb),
                        rhs: Box::new(rb),
                        java_type: JavaType::Long,
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Double);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Unary {
                            op: UnaryOp::LongBitsToDouble,
                            operand: Box::new(anded),
                            java_type: JavaType::Double,
                        },
                    });
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                }
            }
            OpKind::RoundSd | OpKind::RoundSs => {
                if ops.len() >= 3
                    && let (Operand::Reg { reg: dst, .. }, src_op, Operand::Imm(imm)) =
                        (&ops[0], &ops[ops.len() - 2], &ops[ops.len() - 1])
                {
                    let is_double = ins.get_op() == OpKind::RoundSd;
                    let val_d = if is_double {
                        Self::read_operand_fp(image, src_op, true, state, pool)
                    } else {
                        let f = Self::read_operand_fp(image, src_op, false, state, pool);
                        JirExpr::Unary {
                            op: UnaryOp::F2D,
                            operand: Box::new(f),
                            java_type: JavaType::Double,
                        }
                    };
                    let rounded_d = match imm & 3 {
                        1 => JirExpr::Unary {
                            op: UnaryOp::Floor,
                            operand: Box::new(val_d),
                            java_type: JavaType::Double,
                        },
                        2 => JirExpr::Unary {
                            op: UnaryOp::Ceil,
                            operand: Box::new(val_d),
                            java_type: JavaType::Double,
                        },
                        3 => JirExpr::Unary {
                            op: UnaryOp::L2D,
                            operand: Box::new(JirExpr::Unary {
                                op: UnaryOp::D2L,
                                operand: Box::new(val_d),
                                java_type: JavaType::Long,
                            }),
                            java_type: JavaType::Double,
                        },
                        _ => JirExpr::Unary {
                            op: UnaryOp::Rint,
                            operand: Box::new(val_d),
                            java_type: JavaType::Double,
                        },
                    };
                    if is_double {
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Double);
                        stmts.push(JirStmt::Assign {
                            dst: id,
                            expr: rounded_d,
                        });
                        state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                    } else {
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Float);
                        stmts.push(JirStmt::Assign {
                            dst: id,
                            expr: JirExpr::Unary {
                                op: UnaryOp::D2F,
                                operand: Box::new(rounded_d),
                                java_type: JavaType::Float,
                            },
                        });
                        state.insert(MachineLoc::Reg(*dst), AbstractVal::Float);
                    }
                }
            }
            OpKind::AddSd
            | OpKind::SubSd
            | OpKind::MulSd
            | OpKind::DivSd
            | OpKind::AddSs
            | OpKind::SubSs
            | OpKind::MulSs
            | OpKind::DivSs => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    let is_double = matches!(
                        ins.get_op(),
                        OpKind::AddSd | OpKind::SubSd | OpKind::MulSd | OpKind::DivSd
                    );
                    let fp_ty = if is_double {
                        JavaType::Double
                    } else {
                        JavaType::Float
                    };
                    let bin_op = match ins.get_op() {
                        OpKind::AddSd | OpKind::AddSs => BinaryOp::Add,
                        OpKind::SubSd | OpKind::SubSs => BinaryOp::Sub,
                        OpKind::MulSd | OpKind::MulSs => BinaryOp::Mul,
                        OpKind::DivSd | OpKind::DivSs => BinaryOp::Div,
                        _ => unreachable!(),
                    };
                    let (lhs, rhs) = if ops.len() == 3 {
                        (
                            Self::read_operand_fp(image, &ops[1], is_double, state, pool),
                            Self::read_operand_fp(image, &ops[2], is_double, state, pool),
                        )
                    } else if ops.len() == 2 {
                        (
                            Self::read_operand_fp(image, &ops[0], is_double, state, pool),
                            Self::read_operand_fp(image, &ops[1], is_double, state, pool),
                        )
                    } else {
                        return Ok(None);
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &fp_ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Binary {
                            op: bin_op,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            java_type: fp_ty,
                        },
                    });
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if is_double {
                            AbstractVal::Double
                        } else {
                            AbstractVal::Float
                        },
                    );
                }
            }
            OpKind::SqrtSd | OpKind::SqrtSs => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    let src_op = ops.last().unwrap();
                    let val = Self::read_operand_fp(image, src_op, true, state, pool);
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Double);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Unary {
                            op: UnaryOp::Sqrt,
                            operand: Box::new(val),
                            java_type: JavaType::Double,
                        },
                    });
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Double);
                }
            }
            OpKind::CvtSi2Sd | OpKind::CvtSi2Ss => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    let src_op = ops.last().unwrap();
                    let is_double = ins.get_op() == OpKind::CvtSi2Sd;
                    let src_is_long = match src_op {
                        Operand::Reg { width_bits: 64, .. } => true,
                        Operand::Mem(m) => m.get_size_bytes() == 8,
                        _ => false,
                    };
                    let src_val = Self::read_operand_numeric(
                        image,
                        src_op,
                        src_is_long,
                        owner_internal,
                        state,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let (uop, ty, av) = match (src_is_long, is_double) {
                        (false, true) => (UnaryOp::I2D, JavaType::Double, AbstractVal::Double),
                        (true, true) => (UnaryOp::L2D, JavaType::Double, AbstractVal::Double),
                        (false, false) => (UnaryOp::I2F, JavaType::Float, AbstractVal::Float),
                        (true, false) => (UnaryOp::L2F, JavaType::Float, AbstractVal::Float),
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Unary {
                            op: uop,
                            operand: Box::new(src_val),
                            java_type: ty,
                        },
                    });
                    state.insert(MachineLoc::Reg(*dst), av);
                }
            }
            OpKind::CvtTsd2Si | OpKind::CvtSd2Si | OpKind::CvtTss2Si | OpKind::CvtSs2Si => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    src_op,
                ] = ops
                {
                    let from_double = matches!(ins.get_op(), OpKind::CvtTsd2Si | OpKind::CvtSd2Si);
                    let to_long = *width_bits == 64;
                    let src_val = Self::read_operand_fp(image, src_op, from_double, state, pool);
                    let (uop, ty, av) = match (from_double, to_long) {
                        (true, true) => (UnaryOp::D2L, JavaType::Long, AbstractVal::Long),
                        (true, false) => (UnaryOp::D2I, JavaType::Int, AbstractVal::Int),
                        (false, true) => (UnaryOp::F2L, JavaType::Long, AbstractVal::Long),
                        (false, false) => (UnaryOp::F2I, JavaType::Int, AbstractVal::Int),
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Unary {
                            op: uop,
                            operand: Box::new(src_val),
                            java_type: ty,
                        },
                    });
                    state.insert(MachineLoc::Reg(*dst), av);
                }
            }
            OpKind::CvtSs2Sd | OpKind::CvtSd2Ss => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    let to_double = ins.get_op() == OpKind::CvtSs2Sd;
                    let src_op = ops.last().unwrap();
                    let src_val = Self::read_operand_fp(image, src_op, !to_double, state, pool);
                    let (uop, ty, av) = if to_double {
                        (UnaryOp::F2D, JavaType::Double, AbstractVal::Double)
                    } else {
                        (UnaryOp::D2F, JavaType::Float, AbstractVal::Float)
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Unary {
                            op: uop,
                            operand: Box::new(src_val),
                            java_type: ty,
                        },
                    });
                    state.insert(MachineLoc::Reg(*dst), av);
                }
            }
            OpKind::UComiSd | OpKind::UComiSs => {
                if let [lhs_op, rhs_op] = ops {
                    let is_double = ins.get_op() == OpKind::UComiSd;
                    let l = Self::read_operand_fp(image, lhs_op, is_double, state, pool);
                    let r = Self::read_operand_fp(image, rhs_op, is_double, state, pool);
                    *last_flags = Some(FlagState {
                        lhs: l,
                        rhs: r,
                        is_ref_cmp: false,
                        narrow_on_eq: None,
                        is_type_id_range: false,
                    });
                }
            }
            OpKind::MovZx => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    src_op,
                ] = ops
                {
                    let (expr_opt, av) = match src_op {
                        Operand::Mem(m) => Self::lift_mem_load(
                            image,
                            m,
                            *width_bits,
                            MemSignKind::ZeroExtend,
                            owner_internal,
                            state,
                            cur_fields,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        ),
                        Operand::Reg {
                            reg: sreg,
                            width_bits: sw,
                        } => {
                            let base = Self::read_loc_as_int(MachineLoc::Reg(*sreg), state, pool);
                            let masked = match sw {
                                8 => JirExpr::Binary {
                                    op: BinaryOp::And,
                                    lhs: Box::new(base),
                                    rhs: Box::new(JirExpr::ConstInt(0xff)),
                                    java_type: JavaType::Int,
                                },
                                16 => JirExpr::Binary {
                                    op: BinaryOp::And,
                                    lhs: Box::new(base),
                                    rhs: Box::new(JirExpr::ConstInt(0xffff)),
                                    java_type: JavaType::Int,
                                },
                                _ => base,
                            };
                            (Some(masked), AbstractVal::Int)
                        }
                        _ => (Some(JirExpr::ConstInt(0)), AbstractVal::Int),
                    };
                    if let Some(expr) = expr_opt {
                        let ty = expr.get_type();
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                        stmts.push(JirStmt::Assign { dst: id, expr });
                    }
                    state.insert(MachineLoc::Reg(*dst), av);
                }
            }
            OpKind::MovSx => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    src_op,
                ] = ops
                {
                    let raw_expr = match src_op {
                        Operand::Mem(m) => Self::lift_mem_load(
                            image,
                            m,
                            *width_bits,
                            MemSignKind::SignExtend,
                            owner_internal,
                            state,
                            cur_fields,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        )
                        .0
                        .unwrap_or(JirExpr::ConstInt(0)),
                        Operand::Reg {
                            reg: sreg,
                            width_bits: sw,
                        } => {
                            let e = Self::read_loc_as_int(MachineLoc::Reg(*sreg), state, pool);
                            match sw {
                                8 => JirExpr::Unary {
                                    op: UnaryOp::I2B,
                                    operand: Box::new(e),
                                    java_type: JavaType::Int,
                                },
                                16 => JirExpr::Unary {
                                    op: UnaryOp::I2S,
                                    operand: Box::new(e),
                                    java_type: JavaType::Int,
                                },
                                _ => e,
                            }
                        }
                        _ => JirExpr::ConstInt(0),
                    };
                    let (final_expr, av) =
                        if *width_bits == 64 && raw_expr.get_type() != JavaType::Long {
                            (
                                JirExpr::Unary {
                                    op: UnaryOp::I2L,
                                    operand: Box::new(raw_expr),
                                    java_type: JavaType::Long,
                                },
                                AbstractVal::Long,
                            )
                        } else {
                            (raw_expr, AbstractVal::Int)
                        };
                    let ty = final_expr.get_type();
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: final_expr,
                    });
                    state.insert(MachineLoc::Reg(*dst), av);
                }
            }
            OpKind::Lea => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Mem(m),
                ] = ops
                {
                    if m.get_base() == Some(RegId::Rsp) {
                        return Ok(None);
                    }
                    if m.get_base() == Some(heap_reg) {
                        if let Some(idx_reg) = m.get_index() {
                            if m.get_scale() == 8 && m.get_displacement() == 0 {
                                let av = state.get(&MachineLoc::Reg(idx_reg)).cloned().unwrap_or(
                                    AbstractVal::Ref(JavaType::Object(
                                        "java/lang/Object".to_string(),
                                    )),
                                );
                                if matches!(av, AbstractVal::ObjectHubOf { .. }) {
                                    state.insert(MachineLoc::Reg(*dst), av);
                                    return Ok(None);
                                }
                                let ty = av
                                    .to_java_type()
                                    .unwrap_or(JavaType::Object("java/lang/Object".to_string()));
                                let expr = Self::read_loc_with_type(
                                    MachineLoc::Reg(idx_reg),
                                    &ty,
                                    state,
                                    pool,
                                );
                                let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                                stmts.push(JirStmt::Assign { dst: id, expr });
                                state.insert(MachineLoc::Reg(*dst), av);
                                return Ok(None);
                            }
                        } else {
                            let av = Self::classify_heap_constant(m.get_displacement(), meta);
                            state.insert(MachineLoc::Reg(*dst), av.clone());
                            if let Some(ty) = av.to_java_type() {
                                let expr = Self::materialize_abstract(
                                    &av,
                                    MachineLoc::Reg(*dst),
                                    meta,
                                    owner_internal,
                                    pool,
                                    fields,
                                    needs_jdk_bridge,
                                );
                                let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                                stmts.push(JirStmt::Assign { dst: id, expr });
                            }
                            return Ok(None);
                        }
                    }

                    if m.get_index().is_none()
                        && m.get_displacement() < 0
                        && let Some(base_reg) = m.get_base()
                        && let Some(AbstractVal::ObjectTypeIdOf {
                            source_loc,
                            source_type,
                            slot_off,
                        }) = state.get(&MachineLoc::Reg(base_reg)).cloned()
                    {
                        state.insert(
                            MachineLoc::Reg(*dst),
                            AbstractVal::ObjectTypeIdOffset {
                                source_loc,
                                source_type,
                                slot_off,
                                base_type_id: (-m.get_displacement()) as u16,
                            },
                        );
                        return Ok(None);
                    }

                    let is_long = *width_bits == 64;
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let expr = Self::build_lea_arithmetic(m, is_long, state, pool);
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign { dst: id, expr });
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if is_long {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                }
            }
            OpKind::Add
            | OpKind::Sub
            | OpKind::And
            | OpKind::Or
            | OpKind::Xor
            | OpKind::Shl
            | OpKind::Shr
            | OpKind::Sar => {
                if ins.get_op() == OpKind::Xor
                    && enum_imms.get(&ins.get_address()) == Some(&None)
                    && let Some(Operand::Reg { reg: dst, .. }) = ops.first()
                {
                    let ty = JavaType::Object("java/lang/Object".to_string());
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::ConstNull,
                    });
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Null);
                    return Ok(None);
                }
                if ins.get_op() == OpKind::Sub
                    && let [Operand::Reg { .. }, Operand::Reg { reg: src, .. }] = ops
                    && *src == heap_reg
                {
                    return Ok(None);
                }
                if ins.get_op() == OpKind::Shr {
                    if let [Operand::Reg { reg: dst, .. }, Operand::Imm(5)] = ops
                        && matches!(
                            state.get(&MachineLoc::Reg(*dst)),
                            Some(AbstractVal::ObjectHubOf { .. })
                        )
                    {
                        return Ok(None);
                    }
                    if let [Operand::Reg { reg: dst, .. }, Operand::Imm(3)] = ops
                        && state
                            .get(&MachineLoc::Reg(*dst))
                            .is_some_and(|v| v.is_ref_like())
                    {
                        return Ok(None);
                    }
                }
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                {
                    if *dst == RegId::Rsp {
                        return Ok(None);
                    }
                    let is_long = *width_bits == 64;
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let bin_op = match ins.get_op() {
                        OpKind::Add => BinaryOp::Add,
                        OpKind::Sub => BinaryOp::Sub,
                        OpKind::And => BinaryOp::And,
                        OpKind::Or => BinaryOp::Or,
                        OpKind::Xor => BinaryOp::Xor,
                        OpKind::Shl => BinaryOp::Shl,
                        OpKind::Shr => BinaryOp::UShr,
                        OpKind::Sar => BinaryOp::Shr,
                        _ => unreachable!(),
                    };

                    let (lhs, rhs) = if ops.len() == 3 {
                        let l = Self::read_operand_numeric(
                            image,
                            &ops[1],
                            is_long,
                            owner_internal,
                            state,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        );
                        let r = Self::read_operand_numeric(
                            image,
                            &ops[2],
                            false,
                            owner_internal,
                            state,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        );
                        (l, r)
                    } else if ops.len() == 2 {
                        if ins.get_op() == OpKind::Xor && ops[0] == ops[1] {
                            let zero = if is_long {
                                JirExpr::ConstLong(0)
                            } else {
                                JirExpr::ConstInt(0)
                            };
                            let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                            stmts.push(JirStmt::Assign {
                                dst: id,
                                expr: zero.clone(),
                            });
                            state.insert(
                                MachineLoc::Reg(*dst),
                                if is_long {
                                    AbstractVal::Long
                                } else {
                                    AbstractVal::Int
                                },
                            );
                            *last_flags = Some(FlagState {
                                lhs: JirExpr::Local(id, ty),
                                rhs: zero,
                                is_ref_cmp: false,
                                narrow_on_eq: None,
                                is_type_id_range: false,
                            });
                            return Ok(None);
                        }
                        let l = Self::read_operand_numeric(
                            image,
                            &ops[0],
                            is_long,
                            owner_internal,
                            state,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        );
                        let r_long = is_long
                            && !matches!(bin_op, BinaryOp::Shl | BinaryOp::Shr | BinaryOp::UShr);
                        let r = Self::read_operand_numeric(
                            image,
                            &ops[1],
                            r_long,
                            owner_internal,
                            state,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        );
                        (l, r)
                    } else {
                        return Ok(None);
                    };

                    let res_expr = JirExpr::Binary {
                        op: bin_op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        java_type: ty.clone(),
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: res_expr,
                    });
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if is_long {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                    let zero = if is_long {
                        JirExpr::ConstLong(0)
                    } else {
                        JirExpr::ConstInt(0)
                    };
                    *last_flags = Some(FlagState {
                        lhs: JirExpr::Local(id, ty),
                        rhs: zero,
                        is_ref_cmp: false,
                        narrow_on_eq: None,
                        is_type_id_range: false,
                    });
                }
            }
            OpKind::Inc | OpKind::Dec => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                ] = ops
                {
                    let is_long = *width_bits == 64;
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let cur = Self::read_loc_numeric(MachineLoc::Reg(*dst), is_long, state, pool);
                    let one = if is_long {
                        JirExpr::ConstLong(1)
                    } else {
                        JirExpr::ConstInt(1)
                    };
                    let bin_op = if ins.get_op() == OpKind::Inc {
                        BinaryOp::Add
                    } else {
                        BinaryOp::Sub
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Binary {
                            op: bin_op,
                            lhs: Box::new(cur),
                            rhs: Box::new(one),
                            java_type: ty.clone(),
                        },
                    });
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if is_long {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                    let zero = if is_long {
                        JirExpr::ConstLong(0)
                    } else {
                        JirExpr::ConstInt(0)
                    };
                    *last_flags = Some(FlagState {
                        lhs: JirExpr::Local(id, ty),
                        rhs: zero,
                        is_ref_cmp: false,
                        narrow_on_eq: None,
                        is_type_id_range: false,
                    });
                }
            }
            OpKind::IMul => {
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                {
                    let is_long = *width_bits == 64;
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let (lhs, rhs) = if ops.len() == 3 {
                        (
                            Self::read_operand_numeric(
                                image,
                                &ops[1],
                                is_long,
                                owner_internal,
                                state,
                                meta,
                                abi,
                                pool,
                                fields,
                                needs_jdk_bridge,
                            ),
                            Self::read_operand_numeric(
                                image,
                                &ops[2],
                                is_long,
                                owner_internal,
                                state,
                                meta,
                                abi,
                                pool,
                                fields,
                                needs_jdk_bridge,
                            ),
                        )
                    } else if ops.len() == 2 {
                        (
                            Self::read_operand_numeric(
                                image,
                                &ops[0],
                                is_long,
                                owner_internal,
                                state,
                                meta,
                                abi,
                                pool,
                                fields,
                                needs_jdk_bridge,
                            ),
                            Self::read_operand_numeric(
                                image,
                                &ops[1],
                                is_long,
                                owner_internal,
                                state,
                                meta,
                                abi,
                                pool,
                                fields,
                                needs_jdk_bridge,
                            ),
                        )
                    } else {
                        return Ok(None);
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Binary {
                            op: BinaryOp::Mul,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            java_type: ty,
                        },
                    });
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if is_long {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                }
            }
            OpKind::IDiv => {
                if let [divisor_op] = ops {
                    let is_long = matches!(divisor_op, Operand::Reg { width_bits: 64, .. });
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let dividend =
                        Self::read_loc_numeric(MachineLoc::Reg(RegId::Rax), is_long, state, pool);
                    let divisor = Self::read_operand_numeric(
                        image,
                        divisor_op,
                        is_long,
                        owner_internal,
                        state,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let q_id = pool.get_or_alloc(MachineLoc::Reg(RegId::Rax), &ty);
                    let r_id = pool.get_or_alloc(MachineLoc::Reg(RegId::Rdx), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: q_id,
                        expr: JirExpr::Binary {
                            op: BinaryOp::Div,
                            lhs: Box::new(dividend.clone()),
                            rhs: Box::new(divisor.clone()),
                            java_type: ty.clone(),
                        },
                    });
                    stmts.push(JirStmt::Assign {
                        dst: r_id,
                        expr: JirExpr::Binary {
                            op: BinaryOp::Rem,
                            lhs: Box::new(dividend),
                            rhs: Box::new(divisor),
                            java_type: ty,
                        },
                    });
                    let av = if is_long {
                        AbstractVal::Long
                    } else {
                        AbstractVal::Int
                    };
                    state.insert(MachineLoc::Reg(RegId::Rax), av.clone());
                    state.insert(MachineLoc::Reg(RegId::Rdx), av);
                }
            }
            OpKind::Cdq | OpKind::Cqo => {}
            OpKind::Neg
            | OpKind::Not
            | OpKind::PopCnt
            | OpKind::LzCnt
            | OpKind::TzCnt
            | OpKind::Bswap => {
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                {
                    let is_long = *width_bits == 64;
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let src_op = ops.get(1).unwrap_or(&ops[0]);
                    let val = Self::read_operand_numeric(
                        image,
                        src_op,
                        is_long,
                        owner_internal,
                        state,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let uop = match ins.get_op() {
                        OpKind::Neg => UnaryOp::Neg,
                        OpKind::Not => UnaryOp::BitNot,
                        OpKind::PopCnt => UnaryOp::PopCnt,
                        OpKind::LzCnt => UnaryOp::LzCnt,
                        OpKind::TzCnt => UnaryOp::TzCnt,
                        OpKind::Bswap => UnaryOp::Bswap,
                        _ => unreachable!(),
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Unary {
                            op: uop,
                            operand: Box::new(val),
                            java_type: ty,
                        },
                    });
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if is_long {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                }
            }
            OpKind::Cmp => {
                if let [lhs_op, rhs_op] = ops {
                    if let Some((src_loc, target_cls)) =
                        Self::detect_hub_cmp_narrow(ops, state, meta)
                    {
                        let obj_expr = Self::read_loc_with_type(
                            src_loc,
                            &JavaType::Object("java/lang/Object".to_string()),
                            state,
                            pool,
                        );
                        *last_flags = Some(FlagState {
                            lhs: JirExpr::InstanceOf {
                                expr: Box::new(obj_expr),
                                class_name: target_cls.clone(),
                            },
                            rhs: JirExpr::ConstInt(1),
                            is_ref_cmp: false,
                            narrow_on_eq: Some((src_loc, target_cls)),
                            is_type_id_range: false,
                        });
                        return Ok(None);
                    }
                    if let Some((src_loc, target_cls, is_range)) =
                        Self::detect_type_id_range_narrow(ops, state, m4_ctx)
                    {
                        let obj_expr = Self::read_loc_with_type(
                            src_loc,
                            &JavaType::Object("java/lang/Object".to_string()),
                            state,
                            pool,
                        );
                        *last_flags = Some(FlagState {
                            lhs: JirExpr::InstanceOf {
                                expr: Box::new(obj_expr),
                                class_name: target_cls.clone(),
                            },
                            rhs: JirExpr::ConstInt(1),
                            is_ref_cmp: false,
                            narrow_on_eq: Some((src_loc, target_cls)),
                            is_type_id_range: is_range,
                        });
                        return Ok(None);
                    }

                    let lhs_is_heap =
                        matches!(lhs_op, Operand::Reg { reg, .. } if *reg == heap_reg);
                    let rhs_is_heap =
                        matches!(rhs_op, Operand::Reg { reg, .. } if *reg == heap_reg);
                    if lhs_is_heap || rhs_is_heap {
                        let ref_op = if rhs_is_heap { lhs_op } else { rhs_op };
                        let ref_expr = Self::read_operand_ref(ref_op, state, pool);
                        *last_flags = Some(FlagState {
                            lhs: ref_expr,
                            rhs: JirExpr::ConstNull,
                            is_ref_cmp: true,
                            narrow_on_eq: None,
                            is_type_id_range: false,
                        });
                    } else {
                        let lhs_ref = Self::operand_is_ref(lhs_op, state);
                        let rhs_ref = Self::operand_is_ref(rhs_op, state);
                        if lhs_ref && rhs_ref {
                            let l = Self::read_operand_ref(lhs_op, state, pool);
                            let r = Self::read_operand_ref(rhs_op, state, pool);
                            *last_flags = Some(FlagState {
                                lhs: l,
                                rhs: r,
                                is_ref_cmp: true,
                                narrow_on_eq: None,
                                is_type_id_range: false,
                            });
                        } else {
                            let is_long = Self::operand_is_64_int(lhs_op, state)
                                || Self::operand_is_64_int(rhs_op, state);
                            let mut l = if lhs_ref {
                                Self::read_operand_ref(lhs_op, state, pool)
                            } else {
                                Self::read_operand_numeric(
                                    image,
                                    lhs_op,
                                    is_long,
                                    owner_internal,
                                    state,
                                    meta,
                                    abi,
                                    pool,
                                    fields,
                                    needs_jdk_bridge,
                                )
                            };
                            let mut r = if rhs_ref {
                                Self::read_operand_ref(rhs_op, state, pool)
                            } else {
                                Self::read_operand_numeric(
                                    image,
                                    rhs_op,
                                    is_long,
                                    owner_internal,
                                    state,
                                    meta,
                                    abi,
                                    pool,
                                    fields,
                                    needs_jdk_bridge,
                                )
                            };
                            let mut is_ref_cmp = false;
                            if l.get_type().is_reference()
                                && matches!(r, JirExpr::ConstInt(0) | JirExpr::ConstLong(0))
                            {
                                r = JirExpr::ConstNull;
                                is_ref_cmp = true;
                            } else if r.get_type().is_reference()
                                && matches!(l, JirExpr::ConstInt(0) | JirExpr::ConstLong(0))
                            {
                                l = JirExpr::ConstNull;
                                is_ref_cmp = true;
                            } else if l.get_type().is_reference() && r.get_type().is_reference() {
                                is_ref_cmp = true;
                            }
                            *last_flags = Some(FlagState {
                                lhs: l,
                                rhs: r,
                                is_ref_cmp,
                                narrow_on_eq: None,
                                is_type_id_range: false,
                            });
                        }
                    }
                }
            }
            OpKind::Test => {
                if let [lhs_op, rhs_op] = ops {
                    if lhs_op == rhs_op && Self::operand_is_ref(lhs_op, state) {
                        let ref_expr = Self::read_operand_ref(lhs_op, state, pool);
                        *last_flags = Some(FlagState {
                            lhs: ref_expr,
                            rhs: JirExpr::ConstNull,
                            is_ref_cmp: true,
                            narrow_on_eq: None,
                            is_type_id_range: false,
                        });
                    } else {
                        let is_long = Self::operand_is_64_int(lhs_op, state);
                        let l = Self::read_operand_numeric(
                            image,
                            lhs_op,
                            is_long,
                            owner_internal,
                            state,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        );
                        let mut r = Self::read_operand_numeric(
                            image,
                            rhs_op,
                            is_long,
                            owner_internal,
                            state,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        );
                        let lhs_narrow_width = match lhs_op {
                            Operand::Reg { width_bits, .. } => Some(*width_bits),
                            Operand::Mem(m) => Some((m.get_size_bytes() as u16) * 8),
                            _ => None,
                        };
                        if let (Some(lw), Operand::Imm(imm)) = (lhs_narrow_width, rhs_op) {
                            if lw == 8 {
                                r = JirExpr::ConstInt((*imm as i32) & 0xff);
                            } else if lw == 16 {
                                r = JirExpr::ConstInt((*imm as i32) & 0xffff);
                            }
                        }
                        let tested = if lhs_op == rhs_op {
                            l
                        } else {
                            let ty = if is_long {
                                JavaType::Long
                            } else {
                                JavaType::Int
                            };
                            JirExpr::Binary {
                                op: BinaryOp::And,
                                lhs: Box::new(l),
                                rhs: Box::new(r),
                                java_type: ty,
                            }
                        };
                        let zero = if is_long {
                            JirExpr::ConstLong(0)
                        } else {
                            JirExpr::ConstInt(0)
                        };
                        *last_flags = Some(FlagState {
                            lhs: tested,
                            rhs: zero,
                            is_ref_cmp: false,
                            narrow_on_eq: None,
                            is_type_id_range: false,
                        });
                    }
                }
            }
            OpKind::CMov(cc) => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    src_op,
                ] = ops
                {
                    if let Operand::Reg { reg: src, .. } = src_op
                        && matches!(
                            (
                                state.get(&MachineLoc::Reg(*dst)),
                                state.get(&MachineLoc::Reg(*src))
                            ),
                            (
                                Some(AbstractVal::ObjectHubOf { .. }),
                                Some(AbstractVal::Null)
                            )
                        )
                    {
                        return Ok(None);
                    }
                    if let Some(flags) = last_flags.clone() {
                        let is_long = *width_bits == 64;
                        let ty = if is_long {
                            JavaType::Long
                        } else {
                            JavaType::Int
                        };
                        let true_val = Self::read_operand_numeric(
                            image,
                            src_op,
                            is_long,
                            owner_internal,
                            state,
                            meta,
                            abi,
                            pool,
                            fields,
                            needs_jdk_bridge,
                        );
                        let false_val =
                            Self::read_loc_numeric(MachineLoc::Reg(*dst), is_long, state, pool);
                        let cmp = Self::map_cc(cc, flags.is_ref_cmp);
                        let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                        stmts.push(JirStmt::Assign {
                            dst: id,
                            expr: JirExpr::Select {
                                lhs: Box::new(flags.lhs),
                                rhs: Box::new(flags.rhs),
                                cmp,
                                true_val: Box::new(true_val),
                                false_val: Box::new(false_val),
                                java_type: ty,
                            },
                        });
                        state.insert(
                            MachineLoc::Reg(*dst),
                            if is_long {
                                AbstractVal::Long
                            } else {
                                AbstractVal::Int
                            },
                        );
                    }
                }
            }
            OpKind::SetCc(cc) => {
                if let [Operand::Reg { reg: dst, .. }] = ops
                    && let Some(flags) = last_flags.clone()
                {
                    let cmp = Self::map_cc(cc, flags.is_ref_cmp);
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &JavaType::Int);
                    stmts.push(JirStmt::Assign {
                        dst: id,
                        expr: JirExpr::Select {
                            lhs: Box::new(flags.lhs),
                            rhs: Box::new(flags.rhs),
                            cmp,
                            true_val: Box::new(JirExpr::ConstInt(1)),
                            false_val: Box::new(JirExpr::ConstInt(0)),
                            java_type: JavaType::Int,
                        },
                    });
                    state.insert(MachineLoc::Reg(*dst), AbstractVal::Int);
                }
            }
            OpKind::Jmp => {
                if let Some(Operand::BranchTarget(target)) = ops.first()
                    && let Some(tid) = cfg.get_block_by_va(*target)
                {
                    Self::emit_edge_coercions(state, &block_in[tid], fields.skeleton, pool, stmts);
                    return Ok(Some(JirTerminator::Goto(BlockId(tid as u32))));
                }
            }
            OpKind::Jcc(cc) => {
                if let Some(Operand::BranchTarget(target)) = ops.first() {
                    let true_bid = cfg
                        .get_block_by_va(*target)
                        .unwrap_or_else(|| blk.successors.first().copied().unwrap_or(0));
                    let false_bid = blk
                        .successors
                        .iter()
                        .copied()
                        .find(|&s| s != true_bid)
                        .unwrap_or(true_bid);
                    if let Some(flags) = last_flags.clone() {
                        let mut final_true = BlockId(true_bid as u32);
                        let mut final_false = BlockId(false_bid as u32);
                        let mut true_state = state.clone();
                        let mut false_state = state.clone();

                        if let Some((nloc, ref ncls)) = flags.narrow_on_eq {
                            let match_is_true = if flags.is_type_id_range {
                                matches!(cc, ConditionCode::Below | ConditionCode::BelowEq)
                            } else {
                                cc == ConditionCode::Eq
                            };
                            let match_is_false = if flags.is_type_id_range {
                                matches!(cc, ConditionCode::Above | ConditionCode::AboveEq)
                            } else {
                                cc == ConditionCode::Ne
                            };
                            if match_is_true || match_is_false {
                                let match_bid = if match_is_true { true_bid } else { false_bid };
                                let src_ty = state
                                    .get(&nloc)
                                    .and_then(|v| v.to_java_type())
                                    .map(|t| LocalPool::canonicalize_type(&t));
                                let dst_ty = block_in[match_bid]
                                    .get(&nloc)
                                    .and_then(|v| v.to_java_type())
                                    .map(|t| LocalPool::canonicalize_type(&t));
                                if let (Some(sty), Some(dty)) = (src_ty, dst_ty)
                                    && sty != dty
                                    && sty.is_reference()
                                    && dty.is_reference()
                                {
                                    let src_id = pool.get_or_alloc(nloc, &sty);
                                    let dst_id = pool.get_or_alloc(nloc, &dty);
                                    let tramp_id =
                                        BlockId((base_block_count + extra_blocks.len()) as u32);
                                    extra_blocks.push(JirBlock::new(
                                        tramp_id,
                                        blk.start_va,
                                        vec![JirStmt::Assign {
                                            dst: dst_id,
                                            expr: JirExpr::CheckCast {
                                                expr: Box::new(JirExpr::Local(src_id, sty)),
                                                class_name: ncls.clone(),
                                                java_type: dty,
                                            },
                                        }],
                                        JirTerminator::Goto(BlockId(match_bid as u32)),
                                    ));
                                    if match_is_true {
                                        final_true = tramp_id;
                                        true_state.remove(&nloc);
                                    } else {
                                        final_false = tramp_id;
                                        false_state.remove(&nloc);
                                    }
                                }
                            }
                        }

                        Self::emit_edge_coercions(
                            &true_state,
                            &block_in[true_bid],
                            fields.skeleton,
                            pool,
                            stmts,
                        );
                        if false_bid != true_bid {
                            Self::emit_edge_coercions(
                                &false_state,
                                &block_in[false_bid],
                                fields.skeleton,
                                pool,
                                stmts,
                            );
                        }
                        let cmp = if flags.is_type_id_range {
                            match cc {
                                ConditionCode::Below | ConditionCode::BelowEq => JirCmp::Eq,
                                ConditionCode::Above | ConditionCode::AboveEq => JirCmp::Ne,
                                _ => Self::map_cc(cc, flags.is_ref_cmp),
                            }
                        } else {
                            Self::map_cc(cc, flags.is_ref_cmp)
                        };
                        return Ok(Some(JirTerminator::CondBranch {
                            lhs: flags.lhs,
                            rhs: flags.rhs,
                            cmp,
                            true_target: final_true,
                            false_target: final_false,
                        }));
                    } else {
                        Self::emit_edge_coercions(
                            state,
                            &block_in[false_bid],
                            fields.skeleton,
                            pool,
                            stmts,
                        );
                        return Ok(Some(JirTerminator::Goto(BlockId(false_bid as u32))));
                    }
                }
            }
            OpKind::Ret => {
                if *sig.get_return_type() == JavaType::Void {
                    return Ok(Some(JirTerminator::Return(None)));
                }
                let rreg = if matches!(sig.get_return_type(), JavaType::Float | JavaType::Double) {
                    abi.get_float_return_register()
                } else {
                    abi.get_int_return_register()
                };
                let rv = Self::read_loc_with_type(
                    MachineLoc::Reg(rreg),
                    sig.get_return_type(),
                    state,
                    pool,
                );
                return Ok(Some(JirTerminator::Return(Some(rv))));
            }
            OpKind::Rol | OpKind::Ror => {
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                {
                    let (src_op, shift_op) = if ops.len() == 3 {
                        (&ops[1], &ops[2])
                    } else if ops.len() == 2 {
                        (&ops[0], &ops[1])
                    } else {
                        return Ok(None);
                    };
                    let is_long = *width_bits == 64;
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let val = Self::read_operand_numeric(
                        image,
                        src_op,
                        is_long,
                        owner_internal,
                        state,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let shift = Self::read_operand_numeric(
                        image,
                        shift_op,
                        false,
                        owner_internal,
                        state,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let bits = if is_long { 64 } else { 32 };
                    let inv_shift = JirExpr::Binary {
                        op: BinaryOp::Sub,
                        lhs: Box::new(JirExpr::ConstInt(bits)),
                        rhs: Box::new(shift.clone()),
                        java_type: JavaType::Int,
                    };
                    let (op1, op2) = if ins.get_op() == OpKind::Rol {
                        (BinaryOp::Shl, BinaryOp::UShr)
                    } else {
                        (BinaryOp::UShr, BinaryOp::Shl)
                    };
                    let expr = JirExpr::Binary {
                        op: BinaryOp::Or,
                        lhs: Box::new(JirExpr::Binary {
                            op: op1,
                            lhs: Box::new(val.clone()),
                            rhs: Box::new(shift),
                            java_type: ty.clone(),
                        }),
                        rhs: Box::new(JirExpr::Binary {
                            op: op2,
                            lhs: Box::new(val),
                            rhs: Box::new(inv_shift),
                            java_type: ty.clone(),
                        }),
                        java_type: ty.clone(),
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(*dst), &ty);
                    stmts.push(JirStmt::Assign { dst: id, expr });
                    state.insert(
                        MachineLoc::Reg(*dst),
                        if is_long {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                }
            }
            OpKind::Bt => {
                if let [base_op, bit_op] = ops {
                    let is_long = match base_op {
                        Operand::Reg { width_bits: 64, .. } => true,
                        Operand::Mem(m) => m.get_size_bytes() == 8,
                        _ => false,
                    };
                    let val = Self::read_operand_numeric(
                        image,
                        base_op,
                        is_long,
                        owner_internal,
                        state,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let bit = Self::read_operand_numeric(
                        image,
                        bit_op,
                        false,
                        owner_internal,
                        state,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let bit_val = if is_long {
                        JirExpr::Unary {
                            op: UnaryOp::L2I,
                            operand: Box::new(JirExpr::Binary {
                                op: BinaryOp::And,
                                lhs: Box::new(JirExpr::Binary {
                                    op: BinaryOp::UShr,
                                    lhs: Box::new(val),
                                    rhs: Box::new(bit),
                                    java_type: JavaType::Long,
                                }),
                                rhs: Box::new(JirExpr::ConstLong(1)),
                                java_type: JavaType::Long,
                            }),
                            java_type: JavaType::Int,
                        }
                    } else {
                        JirExpr::Binary {
                            op: BinaryOp::And,
                            lhs: Box::new(JirExpr::Binary {
                                op: BinaryOp::UShr,
                                lhs: Box::new(val),
                                rhs: Box::new(bit),
                                java_type: JavaType::Int,
                            }),
                            rhs: Box::new(JirExpr::ConstInt(1)),
                            java_type: JavaType::Int,
                        }
                    };
                    *last_flags = Some(FlagState {
                        lhs: JirExpr::ConstInt(0),
                        rhs: bit_val,
                        is_ref_cmp: false,
                        narrow_on_eq: None,
                        is_type_id_range: false,
                    });
                }
            }
            OpKind::CmpXchg => {
                *last_flags = Some(FlagState {
                    lhs: JirExpr::ConstInt(0),
                    rhs: JirExpr::ConstInt(0),
                    is_ref_cmp: false,
                    narrow_on_eq: None,
                    is_type_id_range: false,
                });
            }
            OpKind::XAdd => {
                if let [
                    Operand::Mem(m),
                    Operand::Reg {
                        reg: src,
                        width_bits,
                    },
                ] = ops
                {
                    let is_long = *width_bits == 64 || m.get_size_bytes() == 8;
                    let ty = if is_long {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let (old_opt, _) = Self::lift_mem_load(
                        image,
                        m,
                        if is_long { 64 } else { 32 },
                        MemSignKind::Neutral,
                        owner_internal,
                        state,
                        cur_fields,
                        meta,
                        abi,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let old_val = old_opt.unwrap_or({
                        if is_long {
                            JirExpr::ConstLong(0)
                        } else {
                            JirExpr::ConstInt(0)
                        }
                    });
                    let delta_val =
                        Self::read_loc_numeric(MachineLoc::Reg(*src), is_long, state, pool);
                    let old_tmp = pool.alloc_temp(&ty);
                    stmts.push(JirStmt::Assign {
                        dst: old_tmp,
                        expr: old_val,
                    });
                    let sum_expr = JirExpr::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(JirExpr::Local(old_tmp, ty.clone())),
                        rhs: Box::new(delta_val),
                        java_type: ty.clone(),
                    };
                    let sum_id = pool.get_or_alloc(MachineLoc::Reg(*src), &ty);
                    stmts.push(JirStmt::Assign {
                        dst: sum_id,
                        expr: sum_expr,
                    });
                    Self::lift_mem_store(
                        m,
                        Operand::Reg {
                            reg: *src,
                            width_bits: *width_bits,
                        },
                        owner_internal,
                        state,
                        meta,
                        &m4_ctx.jdk,
                        abi,
                        pool,
                        fields,
                        stmts,
                        needs_jdk_bridge,
                    );
                    stmts.push(JirStmt::Assign {
                        dst: sum_id,
                        expr: JirExpr::Local(old_tmp, ty.clone()),
                    });
                    state.insert(
                        MachineLoc::Reg(*src),
                        if is_long {
                            AbstractVal::Long
                        } else {
                            AbstractVal::Int
                        },
                    );
                    let zero = if is_long {
                        JirExpr::ConstLong(0)
                    } else {
                        JirExpr::ConstInt(0)
                    };
                    *last_flags = Some(FlagState {
                        lhs: JirExpr::Local(old_tmp, ty),
                        rhs: zero,
                        is_ref_cmp: false,
                        narrow_on_eq: None,
                        is_type_id_range: false,
                    });
                }
            }
            OpKind::VecTest => {
                *last_flags = Some(FlagState {
                    lhs: JirExpr::ConstInt(0),
                    rhs: JirExpr::ConstInt(0),
                    is_ref_cmp: false,
                    narrow_on_eq: None,
                    is_type_id_range: false,
                });
            }
            OpKind::RepStosb
            | OpKind::RepMovsb
            | OpKind::VecMov
            | OpKind::VecOr
            | OpKind::VecCmpEq
            | OpKind::Push
            | OpKind::Pop => {}
            OpKind::Call => {
                let start = stmts.len();
                let term = Self::lift_call(
                    ins,
                    method,
                    all_sigs,
                    m4_ctx,
                    meta,
                    abi,
                    options,
                    fields.skeleton,
                    state,
                    pool,
                    diagnostics,
                    stmts,
                    needs_jdk_bridge,
                )?;
                if fields.existing_instance_fields.is_none()
                    && let [Operand::BranchTarget(_)] = ops
                    && let Some(JirStmt::Invoke {
                        kind: InvokeKind::Virtual,
                        owner,
                        ..
                    }) = stmts[start..].last()
                    && (m4_ctx.jdk.is_assignable_to(owner, "java/io/Writer")
                        || m4_ctx.jdk.is_assignable_to(owner, "java/io/OutputStream"))
                {
                    fields.trace.calls.insert(ins.get_address(), owner.clone());
                }
                if term.is_some() {
                    return Ok(term);
                }
            }
            OpKind::Trap => {
                return Ok(Some(JirTerminator::ThrowNew {
                    exception_class: "java/lang/InternalError".to_string(),
                    message: Some(format!("native trap at 0x{:x}", ins.get_address())),
                }));
            }
            _ => {
                let msg = format!(
                    "unsupported instruction '{}' at 0x{:x}",
                    ins.get_text(),
                    ins.get_address()
                );
                if options.is_strict() {
                    return Err(IrError::StrictLift {
                        method: method.get_qualified_name(),
                        va: ins.get_address(),
                        reason: msg,
                    });
                }
                diagnostics.push(LiftDiagnostic::new(
                    method.get_qualified_name(),
                    ins.get_address(),
                    "warning".to_string(),
                    msg,
                ));
            }
        }
        Ok(None)
    }

    fn extract_vtable_call_target(
        op0: &Operand,
        state: &AbstractState,
        heap_reg: RegId,
        vtable_base: i64,
    ) -> Option<(JavaType, usize)> {
        match op0 {
            Operand::Reg { reg, .. } => {
                if let Some(AbstractVal::VtableTarget {
                    receiver_type,
                    vtable_slot,
                }) = state.get(&MachineLoc::Reg(*reg))
                {
                    return Some((receiver_type.clone(), *vtable_slot));
                }
                None
            }
            Operand::Mem(m) => {
                if m.get_base() == Some(heap_reg)
                    && m.get_scale() == 8
                    && m.get_displacement() >= vtable_base
                    && (m.get_displacement() - vtable_base) % 8 == 0
                    && let Some(idx_reg) = m.get_index()
                    && let Some(AbstractVal::ObjectHubOf { source_type, .. }) =
                        state.get(&MachineLoc::Reg(idx_reg))
                {
                    return Some((
                        source_type.clone(),
                        ((m.get_displacement() - vtable_base) / 8) as usize,
                    ));
                }
                None
            }
            _ => None,
        }
    }

    fn resolve_vtable_return_type(
        receiver_type: &JavaType,
        vtable_slot: usize,
        state: &AbstractState,
        all_sigs: &HashMap<u64, MethodSignature>,
        m4_ctx: &M4CallContext,
        abi: &dyn TargetAbi,
    ) -> Option<JavaType> {
        let recv_cls = receiver_type.get_internal_name();
        if recv_cls == "java/lang/Object" && vtable_slot >= 12 {
            return None;
        }
        let (mname, sample_owner, sample_va) =
            m4_ctx.vtable_index.resolve(&recv_cls, vtable_slot)?;
        if m4_ctx.jdk.contains_class(&recv_cls) {
            let (int_hints, fp_hints) = Self::build_call_hints(state, abi);
            if let Some(jsig) = m4_ctx.jdk.resolve_public_call(
                &recv_cls,
                mname,
                &int_hints,
                &fp_hints,
                None,
                None,
                Some(true),
            ) {
                return Some(jsig.get_return_type().clone());
            }
        }
        if let Some(csig) = all_sigs.get(sample_va) {
            return Some(csig.get_return_type().clone());
        }
        if m4_ctx.jdk.contains_class(sample_owner) {
            let (int_hints, fp_hints) = Self::build_call_hints(state, abi);
            if let Some(jsig) = m4_ctx.jdk.resolve_public_call(
                sample_owner,
                mname,
                &int_hints,
                &fp_hints,
                None,
                None,
                Some(true),
            ) {
                return Some(jsig.get_return_type().clone());
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_indirect_vtable_call(
        op0: &Operand,
        all_sigs: &HashMap<u64, MethodSignature>,
        m4_ctx: &M4CallContext,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        skeleton: &FieldSkeleton,
        state: &mut AbstractState,
        pool: &mut LocalPool,
        stmts: &mut Vec<JirStmt>,
    ) {
        let heap_reg = abi.get_heap_base_register();
        let Some((receiver_type, vtable_slot)) = Self::extract_vtable_call_target(
            op0,
            state,
            heap_reg,
            meta.get_vtable_base_offset() as i64,
        ) else {
            return;
        };
        let recv_cls = receiver_type.get_internal_name();
        if recv_cls == "java/lang/Object" && vtable_slot >= 12 {
            return;
        }
        let Some((mname, sample_owner, sample_va)) =
            m4_ctx.vtable_index.resolve(&recv_cls, vtable_slot)
        else {
            return;
        };

        let param_regs = abi.get_java_int_param_registers();
        let fp_regs = abi.get_java_float_param_registers();
        let ret_reg = abi.get_int_return_register();
        let fp_ret_reg = abi.get_float_return_register();

        let try_jdk_owner = if m4_ctx.jdk.contains_class(&recv_cls) {
            Some(recv_cls.as_str())
        } else if all_sigs.contains_key(sample_va) {
            None
        } else if m4_ctx.jdk.contains_class(sample_owner) {
            Some(sample_owner.as_str())
        } else {
            None
        };

        if let Some(jdk_owner) = try_jdk_owner {
            let (int_hints, fp_hints) = Self::build_call_hints(state, abi);
            if let Some(jsig) = m4_ctx.jdk.resolve_public_call(
                jdk_owner,
                mname,
                &int_hints,
                &fp_hints,
                None,
                None,
                Some(true),
            ) && !jsig.is_static()
            {
                let mut args = Vec::with_capacity(jsig.get_params().len() + 1);
                let recv = Self::read_loc_with_type(
                    MachineLoc::Reg(param_regs[0]),
                    &JavaType::Object(jsig.get_owner().to_string()),
                    state,
                    pool,
                );
                args.push(recv);
                let mut int_idx = 1usize;
                let mut fp_idx = 0usize;
                for pty in jsig.get_params() {
                    if matches!(pty, JavaType::Float | JavaType::Double) {
                        let expr = if let Some(&freg) = fp_regs.get(fp_idx) {
                            fp_idx += 1;
                            Self::read_loc_fp(
                                MachineLoc::Reg(freg),
                                *pty == JavaType::Double,
                                state,
                                pool,
                            )
                        } else {
                            JirExpr::ConstDouble(0.0)
                        };
                        args.push(expr);
                    } else {
                        let expr = Self::read_call_arg(int_idx, pty, param_regs, state, pool);
                        int_idx += 1;
                        args.push(expr);
                    }
                }
                let kind = jsig.invoke_kind();
                let rty = jsig.get_return_type();
                let dst = if *rty == JavaType::Void {
                    None
                } else {
                    let rreg = if matches!(rty, JavaType::Float | JavaType::Double) {
                        fp_ret_reg
                    } else {
                        ret_reg
                    };
                    let id = pool.get_or_alloc(MachineLoc::Reg(rreg), rty);
                    state.insert(MachineLoc::Reg(rreg), Self::java_type_to_abstract(rty));
                    Some(id)
                };
                stmts.push(JirStmt::Invoke {
                    dst,
                    kind,
                    owner: jsig.get_owner().to_string(),
                    name: jsig.get_name().to_string(),
                    desc: jsig.get_descriptor().to_string(),
                    args,
                    return_type: rty.clone(),
                });
                return;
            }
        }

        if let Some(csig) = all_sigs.get(sample_va) {
            let mut args = Vec::with_capacity(csig.get_params().len() + 1);
            let recv = Self::read_loc_with_type(
                MachineLoc::Reg(param_regs[0]),
                &JavaType::Object(recv_cls.clone()),
                state,
                pool,
            );
            args.push(recv);
            let mut int_idx = 1usize;
            let mut fp_idx = 0usize;
            for pty in csig.get_params() {
                if matches!(pty, JavaType::Float | JavaType::Double) {
                    let expr = if let Some(&freg) = fp_regs.get(fp_idx) {
                        fp_idx += 1;
                        Self::read_loc_fp(
                            MachineLoc::Reg(freg),
                            *pty == JavaType::Double,
                            state,
                            pool,
                        )
                    } else {
                        JirExpr::ConstDouble(0.0)
                    };
                    args.push(expr);
                } else {
                    let expr = Self::read_call_arg(int_idx, pty, param_regs, state, pool);
                    int_idx += 1;
                    args.push(expr);
                }
            }
            let kind = if skeleton.is_interface_class(&recv_cls) {
                InvokeKind::Interface
            } else {
                InvokeKind::Virtual
            };
            let rty = csig.get_return_type();
            let dst = if *rty == JavaType::Void {
                None
            } else {
                let rreg = if matches!(rty, JavaType::Float | JavaType::Double) {
                    fp_ret_reg
                } else {
                    ret_reg
                };
                let id = pool.get_or_alloc(MachineLoc::Reg(rreg), rty);
                state.insert(MachineLoc::Reg(rreg), Self::java_type_to_abstract(rty));
                Some(id)
            };
            stmts.push(JirStmt::Invoke {
                dst,
                kind,
                owner: recv_cls,
                name: mname.clone(),
                desc: csig.get_descriptor(),
                args,
                return_type: rty.clone(),
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_call(
        ins: &DecodedInstruction,
        method: &CompiledMethod,
        all_sigs: &HashMap<u64, MethodSignature>,
        m4_ctx: &M4CallContext,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        options: &LiftOptions,
        skeleton: &FieldSkeleton,
        state: &mut AbstractState,
        pool: &mut LocalPool,
        diagnostics: &mut Vec<LiftDiagnostic>,
        stmts: &mut Vec<JirStmt>,
        needs_jdk_bridge: &mut bool,
    ) -> IrResult<Option<JirTerminator>> {
        let Some(op0) = ins.get_operands().first() else {
            return Ok(None);
        };
        let Operand::BranchTarget(target) = op0 else {
            Self::lift_indirect_vtable_call(
                op0, all_sigs, m4_ctx, meta, abi, skeleton, state, pool, stmts,
            );
            return Ok(None);
        };
        let param_regs = abi.get_java_int_param_registers();
        let fp_regs = abi.get_java_float_param_registers();
        let ret_reg = abi.get_int_return_register();
        let fp_ret_reg = abi.get_float_return_register();

        if let Some(csig) = all_sigs.get(target)
            && let Some(callee) = meta.get_code_info().find_method_at(*target)
        {
            let (owner, call_name) =
                if let Some((app_owner, lifted_name)) = m4_ctx.app_factories.get(target) {
                    (app_owner.clone(), lifted_name.clone())
                } else {
                    (
                        sanitize_internal_name(callee.get_class_name()),
                        callee.get_method_name().to_string(),
                    )
                };
            let mut args = Vec::new();
            if !csig.is_static() {
                let recv = Self::read_loc_with_type(
                    MachineLoc::Reg(param_regs[0]),
                    &JavaType::Object(owner.clone()),
                    state,
                    pool,
                );
                args.push(recv);
            }
            let mut int_idx = if csig.is_static() { 0 } else { 1 };
            let mut fp_idx = 0usize;
            for (i, pty) in csig.get_params().iter().enumerate() {
                if let Some(loc) = m4_ctx
                    .stack_arguments
                    .outgoing(*target, ins.get_address(), i)
                {
                    args.push(match loc {
                        Some(loc) => Self::read_loc_with_type(loc, pty, state, pool),
                        None => JirExpr::ConstNull,
                    });
                } else if matches!(pty, JavaType::Float | JavaType::Double) {
                    let expr = if let Some(&freg) = fp_regs.get(fp_idx) {
                        fp_idx += 1;
                        Self::read_loc_fp(
                            MachineLoc::Reg(freg),
                            *pty == JavaType::Double,
                            state,
                            pool,
                        )
                    } else {
                        JirExpr::ConstDouble(0.0)
                    };
                    args.push(expr);
                } else {
                    let expr = Self::read_call_arg(int_idx, pty, param_regs, state, pool);
                    int_idx += 1;
                    args.push(expr);
                }
            }
            let kind = if csig.is_static() {
                InvokeKind::Static
            } else if call_name == "<init>" {
                InvokeKind::Special
            } else {
                InvokeKind::Virtual
            };
            let dst = if *csig.get_return_type() == JavaType::Void {
                None
            } else {
                let rreg = if matches!(csig.get_return_type(), JavaType::Float | JavaType::Double) {
                    fp_ret_reg
                } else {
                    ret_reg
                };
                let id = pool.get_or_alloc(MachineLoc::Reg(rreg), csig.get_return_type());
                state.insert(
                    MachineLoc::Reg(rreg),
                    Self::java_type_to_abstract(csig.get_return_type()),
                );
                Some(id)
            };
            stmts.push(JirStmt::Invoke {
                dst,
                kind,
                owner,
                name: call_name,
                desc: csig.get_descriptor(),
                args,
                return_type: csig.get_return_type().clone(),
            });
            return Ok(None);
        }

        if let Some((jdk_cls, int_cnt, fp_cnt)) = m4_ctx.jdk_factories.get(target) {
            let (int_hints, fp_hints) = Self::build_call_hints(state, abi);
            if let Some(ctor) = m4_ctx.jdk.resolve_constructor(
                jdk_cls,
                &int_hints,
                &fp_hints,
                Some(*int_cnt),
                Some(*fp_cnt),
            ) {
                let mut args = Vec::with_capacity(ctor.get_params().len());
                let mut int_idx = 0usize;
                let mut fp_idx = 0usize;
                for pty in ctor.get_params() {
                    if matches!(pty, JavaType::Float | JavaType::Double) {
                        let expr = if let Some(&freg) = fp_regs.get(fp_idx) {
                            fp_idx += 1;
                            Self::read_loc_fp(
                                MachineLoc::Reg(freg),
                                *pty == JavaType::Double,
                                state,
                                pool,
                            )
                        } else {
                            JirExpr::ConstDouble(0.0)
                        };
                        args.push(expr);
                    } else {
                        let expr = Self::read_call_arg(int_idx, pty, param_regs, state, pool);
                        int_idx += 1;
                        args.push(expr);
                    }
                }
                let obj_ty = JavaType::Object(jdk_cls.clone());
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
                stmts.push(JirStmt::NewInstance {
                    dst: Some(dst),
                    class_name: jdk_cls.clone(),
                    desc: ctor.get_descriptor().to_string(),
                    args,
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(obj_ty));
                return Ok(None);
            }
        }

        let Some(callee) = meta.get_code_info().find_method_at(*target) else {
            let msg = format!("unresolved call target 0x{target:x}");
            if options.is_strict() {
                return Err(IrError::StrictLift {
                    method: method.get_qualified_name(),
                    va: ins.get_address(),
                    reason: msg,
                });
            }
            diagnostics.push(LiftDiagnostic::new(
                method.get_qualified_name(),
                ins.get_address(),
                "warning".to_string(),
                msg,
            ));
            return Ok(None);
        };

        let qn = callee.get_qualified_name();
        let cls = callee.get_class_name();
        let mname = callee.get_method_name();

        if qn.contains("SafepointSlowpath.")
            || qn.contains("enterSlowPathSafepointCheck")
            || qn == "java.lang.StringUTF16.checkIndex"
            || qn == "java.lang.StringLatin1.checkIndex"
            || qn.contains("ClassInitializationInfo.")
            || qn.contains("EnsureClassInitializedSnippets.")
            || qn.contains("slowPathMonitorEnter")
            || qn.contains("slowPathMonitorExit")
            || qn.contains("MonitorSupport.")
            || qn.contains("RememberedSet.")
            || qn.contains("CardTable.")
            || qn.contains("WriteBarrierSnippets.")
            || qn.contains("BarrierSnippets.")
            || qn == "java.util.LinkedHashMap.afterNodeAccess"
            || qn == "java.util.LinkedHashMap.afterNodeInsertion"
            || qn == "java.util.LinkedHashMap.afterNodeRemoval"
            || qn == "java.lang.AbstractStringBuilder.ensureCapacityNewCoder"
            || qn == "java.lang.AbstractStringBuilder.ensureCapacityInternal"
            || qn == "java.lang.AbstractStringBuilder.inflate"
            || qn == "sun.awt.windows.WWindowPeer.updateFocusableWindowState"
            || qn == "sun.awt.windows.WWindowPeer._toFront"
            || qn == "sun.awt.SunToolkit.checkAndSetPolicy"
            || qn == "java.awt.Component.checkCoalescing"
            || qn == "java.awt.GraphicsEnvironment.checkHeadless"
        {
            return Ok(None);
        }
        if qn == "java.awt.Component.invalidateIfValid" {
            let comp_ty = JavaType::Object("java/awt/Component".to_string());
            let recv =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &comp_ty, state, pool);
            stmts.push(JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/awt/Component".to_string(),
                name: "invalidate".to_string(),
                desc: "()V".to_string(),
                args: vec![recv],
                return_type: JavaType::Void,
            });
            return Ok(None);
        }
        if qn == "java.awt.Component.getFont_NoClientCode" {
            let comp_ty = JavaType::Object("java/awt/Component".to_string());
            let font_ty = JavaType::Object("java/awt/Font".to_string());
            let recv =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &comp_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &font_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Virtual,
                owner: "java/awt/Component".to_string(),
                name: "getFont".to_string(),
                desc: "()Ljava/awt/Font;".to_string(),
                args: vec![recv],
                return_type: font_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(font_ty));
            return Ok(None);
        }
        if qn == "java.awt.Window.toFront_NoClientCode" {
            let win_ty = JavaType::Object("java/awt/Window".to_string());
            let recv =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &win_ty, state, pool);
            stmts.push(JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/awt/Window".to_string(),
                name: "toFront".to_string(),
                desc: "()V".to_string(),
                args: vec![recv],
                return_type: JavaType::Void,
            });
            return Ok(None);
        }
        if qn == "javax.swing.event.EventListenerList.add"
            && let Some(AbstractVal::JComponentListenerListView(comp_ty)) =
                state.get(&MachineLoc::Reg(param_regs[0])).cloned()
        {
            let listener_cls = match state.get(&MachineLoc::Reg(param_regs[1])) {
                Some(AbstractVal::HeapClass(c)) => Some(c.as_str()),
                _ => None,
            };
            let dispatch = match listener_cls {
                Some("java/awt/event/ActionListener") => {
                    if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/AbstractButton".to_string()),
                    ) {
                        Some((
                            "javax/swing/AbstractButton",
                            "addActionListener",
                            "java/awt/event/ActionListener",
                        ))
                    } else if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/JTextField".to_string()),
                    ) {
                        Some((
                            "javax/swing/JTextField",
                            "addActionListener",
                            "java/awt/event/ActionListener",
                        ))
                    } else if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/JComboBox".to_string()),
                    ) {
                        Some((
                            "javax/swing/JComboBox",
                            "addActionListener",
                            "java/awt/event/ActionListener",
                        ))
                    } else {
                        None
                    }
                }
                Some("javax/swing/event/ChangeListener") => {
                    if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/AbstractButton".to_string()),
                    ) {
                        Some((
                            "javax/swing/AbstractButton",
                            "addChangeListener",
                            "javax/swing/event/ChangeListener",
                        ))
                    } else if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/JTabbedPane".to_string()),
                    ) {
                        Some((
                            "javax/swing/JTabbedPane",
                            "addChangeListener",
                            "javax/swing/event/ChangeListener",
                        ))
                    } else if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/JSlider".to_string()),
                    ) {
                        Some((
                            "javax/swing/JSlider",
                            "addChangeListener",
                            "javax/swing/event/ChangeListener",
                        ))
                    } else {
                        None
                    }
                }
                Some("java/awt/event/ItemListener") => {
                    if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/AbstractButton".to_string()),
                    ) {
                        Some((
                            "javax/swing/AbstractButton",
                            "addItemListener",
                            "java/awt/event/ItemListener",
                        ))
                    } else if skeleton.is_subtype(
                        &comp_ty,
                        &JavaType::Object("javax/swing/JComboBox".to_string()),
                    ) {
                        Some((
                            "javax/swing/JComboBox",
                            "addItemListener",
                            "java/awt/event/ItemListener",
                        ))
                    } else {
                        None
                    }
                }
                Some("javax/swing/event/ListSelectionListener") => {
                    if skeleton
                        .is_subtype(&comp_ty, &JavaType::Object("javax/swing/JList".to_string()))
                    {
                        Some((
                            "javax/swing/JList",
                            "addListSelectionListener",
                            "javax/swing/event/ListSelectionListener",
                        ))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((owner_cls, add_name, arg_cls)) = dispatch {
                let owner_ty = JavaType::Object(owner_cls.to_string());
                let arg_ty = JavaType::Object(arg_cls.to_string());
                let recv = Self::read_loc_with_type(
                    MachineLoc::Reg(param_regs[0]),
                    &owner_ty,
                    state,
                    pool,
                );
                let listener =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[2]), &arg_ty, state, pool);
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: owner_cls.to_string(),
                    name: add_name.to_string(),
                    desc: format!("(L{arg_cls};)V"),
                    args: vec![recv, listener],
                    return_type: JavaType::Void,
                });
            }
            return Ok(None);
        }
        if qn == "jdk.internal.util.ArraysSupport.hugeLength"
            || qn == "java.lang.AbstractStringBuilder.newCapacity"
        {
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Int);
            stmts.push(JirStmt::Assign {
                dst,
                expr: JirExpr::ConstInt(2_147_483_639),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return Ok(None);
        }
        if qn == "java.lang.AbstractStringBuilder.appendNull" {
            let sb_ty = JavaType::Object("java/lang/StringBuilder".to_string());
            let recv =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &sb_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &sb_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Virtual,
                owner: "java/lang/StringBuilder".to_string(),
                name: "append".to_string(),
                desc: "(Ljava/lang/String;)Ljava/lang/StringBuilder;".to_string(),
                args: vec![recv, JirExpr::ConstString("null".to_string())],
                return_type: sb_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(sb_ty));
            return Ok(None);
        }
        if qn == "com.oracle.svm.core.jdk.StringInternSupport.intern"
            || qn == "com.oracle.svm.core.jdk.StringInternSupport.doIntern"
        {
            let str_ty = JavaType::Object("java/lang/String".to_string());
            let s = Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &str_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &str_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Virtual,
                owner: "java/lang/String".to_string(),
                name: "intern".to_string(),
                desc: "()Ljava/lang/String;".to_string(),
                args: vec![s],
                return_type: str_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(str_ty));
            return Ok(None);
        }
        if qn == "java.io.FileOutputStream.writeBytes" {
            let fos_ty = JavaType::Object("java/io/FileOutputStream".to_string());
            let barr_ty = JavaType::Array(Box::new(JavaType::Byte));
            let args = vec![
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &fos_ty, state, pool),
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &barr_ty, state, pool),
                Self::read_loc_as_int(MachineLoc::Reg(param_regs[2]), state, pool),
                Self::read_loc_as_int(MachineLoc::Reg(param_regs[3]), state, pool),
            ];
            stmts.push(JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/io/FileOutputStream".to_string(),
                name: "write".to_string(),
                desc: "([BII)V".to_string(),
                args,
                return_type: JavaType::Void,
            });
            return Ok(None);
        }
        if qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.ArrayList$Itr_") {
            let list_ty = JavaType::Object("java/util/ArrayList".to_string());
            let it_ty = JavaType::Object("java/util/Iterator".to_string());
            let recv =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &list_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &it_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Virtual,
                owner: "java/util/ArrayList".to_string(),
                name: "iterator".to_string(),
                desc: "()Ljava/util/Iterator;".to_string(),
                args: vec![recv],
                return_type: it_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(it_ty));
            return Ok(None);
        }
        if qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.HashMap$KeyIterator_")
            || qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.HashMap$ValueIterator_")
            || qn.starts_with("com.oracle.svm.core.code.FactoryMethodHolder.HashMap$EntryIterator_")
        {
            let map_ty = JavaType::Object("java/util/HashMap".to_string());
            let view_method = if qn.contains("ValueIterator") {
                ("values", "()Ljava/util/Collection;", "java/util/Collection")
            } else if qn.contains("EntryIterator") {
                ("entrySet", "()Ljava/util/Set;", "java/util/Set")
            } else {
                ("keySet", "()Ljava/util/Set;", "java/util/Set")
            };
            let view_ty = JavaType::Object(view_method.2.to_string());
            let it_ty = JavaType::Object("java/util/Iterator".to_string());
            let map_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &map_ty, state, pool);
            let view_tmp = pool.alloc_temp(&view_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(view_tmp),
                kind: InvokeKind::Virtual,
                owner: "java/util/HashMap".to_string(),
                name: view_method.0.to_string(),
                desc: view_method.1.to_string(),
                args: vec![map_expr],
                return_type: view_ty.clone(),
            });
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &it_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Interface,
                owner: view_method.2.to_string(),
                name: "iterator".to_string(),
                desc: "()Ljava/util/Iterator;".to_string(),
                args: vec![JirExpr::Local(view_tmp, view_ty)],
                return_type: it_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(it_ty));
            return Ok(None);
        }
        if qn == "java.util.ArrayList.grow" {
            let list_ty = JavaType::Object("java/util/ArrayList".to_string());
            let list_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &list_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &list_ty);
            stmts.push(JirStmt::Assign {
                dst,
                expr: list_expr,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::ArrayListElementsView);
            return Ok(None);
        }
        if qn == "java.util.HashMap.resize"
            || qn == "java.util.HashMap.treeifyBin"
            || qn == "java.util.HashMap$TreeNode.putTreeVal"
            || qn == "java.util.HashMap$TreeNode.split"
        {
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
            stmts.push(JirStmt::Assign {
                dst,
                expr: JirExpr::ConstNull,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Null);
            return Ok(None);
        }
        if qn == "java.util.HashMap$TreeNode.getTreeNode" {
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
            stmts.push(JirStmt::Assign {
                dst,
                expr: JirExpr::ConstNull,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::MapValueProxy);
            return Ok(None);
        }
        if qn == "com.oracle.svm.core.jdk.Jvm.JVM_CurrentTimeMillis" {
            let ret_id = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Long);
            stmts.push(JirStmt::Invoke {
                dst: Some(ret_id),
                kind: InvokeKind::Static,
                owner: "java/lang/System".to_string(),
                name: "currentTimeMillis".to_string(),
                desc: "()J".to_string(),
                args: Vec::new(),
                return_type: JavaType::Long,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
            return Ok(None);
        }
        if qn == "com.oracle.svm.core.jdk.Jvm.JVM_NanoTime" {
            let ret_id = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Long);
            stmts.push(JirStmt::Invoke {
                dst: Some(ret_id),
                kind: InvokeKind::Static,
                owner: "java/lang/System".to_string(),
                name: "nanoTime".to_string(),
                desc: "()J".to_string(),
                args: Vec::new(),
                return_type: JavaType::Long,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
            return Ok(None);
        }
        if qn == "com.oracle.svm.core.jdk.Jvm.JVM_IdentityHashCode"
            || qn
                == "com.oracle.svm.core.identityhashcode.IdentityHashCodeSupport.computeAbsentIdentityHashCode"
        {
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let arg =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &obj_ty, state, pool);
            let ret_id = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Int);
            stmts.push(JirStmt::Invoke {
                dst: Some(ret_id),
                kind: InvokeKind::Static,
                owner: "java/lang/System".to_string(),
                name: "identityHashCode".to_string(),
                desc: "(Ljava/lang/Object;)I".to_string(),
                args: vec![arg],
                return_type: JavaType::Int,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return Ok(None);
        }
        if qn == "java.lang.Shutdown.exit" || qn == "java.lang.System.exit" {
            let code_expr = Self::read_loc_as_int(MachineLoc::Reg(param_regs[0]), state, pool);
            stmts.push(JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Static,
                owner: "java/lang/System".to_string(),
                name: "exit".to_string(),
                desc: "(I)V".to_string(),
                args: vec![code_expr],
                return_type: JavaType::Void,
            });
            return Ok(None);
        }
        if qn == "com.oracle.svm.core.jdk.SystemPropertiesSupport.getCurrentProperty" {
            let str_ty = JavaType::Object("java/lang/String".to_string());
            let key_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &str_ty, state, pool);
            let ret_id = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &str_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(ret_id),
                kind: InvokeKind::Static,
                owner: "java/lang/System".to_string(),
                name: "getProperty".to_string(),
                desc: "(Ljava/lang/String;)Ljava/lang/String;".to_string(),
                args: vec![key_expr],
                return_type: str_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(str_ty));
            return Ok(None);
        }
        if cls == "com.oracle.svm.core.snippets.ImplicitExceptions" {
            if mname.starts_with("create") {
                if let Some(ex_cls) = Self::resolve_implicit_exception_class(mname) {
                    let ex_ty = JavaType::Object(ex_cls.to_string());
                    let ret_id = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &ex_ty);
                    stmts.push(JirStmt::Assign {
                        dst: ret_id,
                        expr: JirExpr::NewObject(ex_cls.to_string()),
                    });
                    state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(ex_ty));
                    return Ok(None);
                }
            } else if mname.starts_with("throwNew")
                && let Some(ex_cls) = Self::resolve_implicit_exception_class(mname)
            {
                let msg = if mname.contains("DivisionByZero") {
                    Some("/ by zero".to_string())
                } else {
                    None
                };
                return Ok(Some(JirTerminator::ThrowNew {
                    exception_class: ex_cls.to_string(),
                    message: msg,
                }));
            }
        }
        if qn.ends_with(".GenScavengeAllocationSupport.slowNewArray") {
            let len_expr = Self::read_loc_as_int(MachineLoc::Reg(param_regs[1]), state, pool);
            let arr_ty =
                JavaType::Array(Box::new(JavaType::Object("java/lang/Object".to_string())));
            let ret_id = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &arr_ty);
            stmts.push(JirStmt::Assign {
                dst: ret_id,
                expr: JirExpr::NewArray {
                    elem_type: JavaType::Object("java/lang/Object".to_string()),
                    length: Box::new(len_expr),
                },
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(arr_ty));
            return Ok(None);
        }
        if qn.ends_with(".GenScavengeAllocationSupport.slowNewInstance") {
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let ret_id = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
            stmts.push(JirStmt::Assign {
                dst: ret_id,
                expr: JirExpr::NewObject("java/lang/Object".to_string()),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(obj_ty));
            return Ok(None);
        }
        if let Some(rest) = qn.strip_prefix("com.oracle.svm.core.code.FactoryThrowMethodHolder.") {
            let ex_short = rest.split('_').next().unwrap_or("RuntimeException");
            let ex_cls = match ex_short {
                "OutOfMemoryError" => "java/lang/OutOfMemoryError",
                "NullPointerException" => "java/lang/NullPointerException",
                "IllegalArgumentException" => "java/lang/IllegalArgumentException",
                "IllegalStateException" => "java/lang/IllegalStateException",
                "IndexOutOfBoundsException" => "java/lang/IndexOutOfBoundsException",
                "ArrayIndexOutOfBoundsException" => "java/lang/ArrayIndexOutOfBoundsException",
                "StringIndexOutOfBoundsException" => "java/lang/StringIndexOutOfBoundsException",
                "ClassCastException" => "java/lang/ClassCastException",
                "ArithmeticException" => "java/lang/ArithmeticException",
                "UnsupportedOperationException" => "java/lang/UnsupportedOperationException",
                "NumberFormatException" => "java/lang/NumberFormatException",
                "NegativeArraySizeException" => "java/lang/NegativeArraySizeException",
                "NoSuchElementException" => "java/util/NoSuchElementException",
                _ => "java/lang/RuntimeException",
            };
            return Ok(Some(JirTerminator::ThrowNew {
                exception_class: ex_cls.to_string(),
                message: None,
            }));
        }
        if qn.contains("Preconditions.outOfBounds") {
            return Ok(Some(JirTerminator::ThrowNew {
                exception_class: "java/lang/IndexOutOfBoundsException".to_string(),
                message: None,
            }));
        }
        if qn.contains("StackOverflowCheckImpl.throwNewStackOverflowError") {
            return Ok(Some(JirTerminator::ThrowNew {
                exception_class: "java/lang/StackOverflowError".to_string(),
                message: None,
            }));
        }
        if qn.contains("SnippetRuntime.unsupportedFeature") {
            return Ok(Some(JirTerminator::ThrowNew {
                exception_class: "java/lang/UnsupportedOperationException".to_string(),
                message: None,
            }));
        }
        if qn.contains("ExceptionUnwind.unwind") {
            let thr_ty = JavaType::Object("java/lang/Throwable".to_string());
            let thr_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &thr_ty, state, pool);
            return Ok(Some(JirTerminator::Rethrow(thr_expr)));
        }

        if (cls == "com.oracle.svm.enterprise.core.sboutlining.concat.SubstrateStringConcatHelper"
            || cls == "java.lang.StringConcatHelper")
            && Self::lift_string_concat_helper(
                mname,
                param_regs,
                ret_reg,
                state,
                pool,
                stmts,
                needs_jdk_bridge,
            )
        {
            return Ok(None);
        }

        if cls.ends_with(".SVMIntrinsicStubsGen") && mname.starts_with("arrayRegionEquals") {
            *needs_jdk_bridge = true;
            let stride = if mname.contains("S4S4") {
                4
            } else if mname.contains("S2S2") {
                2
            } else {
                1
            };
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let args = vec![
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &obj_ty, state, pool),
                Self::read_loc_numeric(MachineLoc::Reg(param_regs[1]), true, state, pool),
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[2]), &obj_ty, state, pool),
                Self::read_loc_numeric(MachineLoc::Reg(param_regs[3]), true, state, pool),
                Self::read_loc_as_int(MachineLoc::Reg(param_regs[4]), state, pool),
                JirExpr::ConstInt(stride),
            ];
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Int);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Static,
                owner: "__g2b_rt/SvmJdkBridge".to_string(),
                name: "arrayRegionEquals".to_string(),
                desc: "(Ljava/lang/Object;JLjava/lang/Object;JII)Z".to_string(),
                args,
                return_type: JavaType::Boolean,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return Ok(None);
        }

        if let Some(recipe) = Self::extract_sboutlining_recipe(&qn) {
            let mut args = Vec::with_capacity(recipe.len());
            let stack_base_off = if state.contains_key(&MachineLoc::Stack(0)) {
                0i64
            } else {
                8i64
            };
            for (idx, ch) in recipe.chars().enumerate() {
                let pty = match ch {
                    'A' => JavaType::Object("java/lang/String".to_string()),
                    'I' => JavaType::Int,
                    'J' => JavaType::Long,
                    'Z' => JavaType::Boolean,
                    'C' => JavaType::Char,
                    'F' => JavaType::Float,
                    'D' => JavaType::Double,
                    _ => JavaType::Object("java/lang/Object".to_string()),
                };
                let expr = if idx < param_regs.len() {
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[idx]), &pty, state, pool)
                } else {
                    let slot = stack_base_off + ((idx - param_regs.len()) as i64) * 8;
                    Self::read_loc_with_type(MachineLoc::Stack(slot), &pty, state, pool)
                };
                args.push(expr);
            }
            let str_ty = JavaType::Object("java/lang/String".to_string());
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &str_ty);
            stmts.push(JirStmt::StringConcat {
                dst,
                recipe: recipe.to_string(),
                args,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(str_ty));
            return Ok(None);
        }

        if qn == "java.util.ArrayList.add" {
            let list_ty = JavaType::Object("java/util/ArrayList".to_string());
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let recv =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &list_ty, state, pool);
            let arg1_is_int = matches!(
                state.get(&MachineLoc::Reg(param_regs[1])),
                Some(AbstractVal::Int)
            );
            let arg2_is_ref = state
                .get(&MachineLoc::Reg(param_regs[2]))
                .is_some_and(|v| v.is_ref_like());
            if arg1_is_int && arg2_is_ref {
                let idx_expr = Self::read_loc_as_int(MachineLoc::Reg(param_regs[1]), state, pool);
                let elem_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[2]), &obj_ty, state, pool);
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: "java/util/ArrayList".to_string(),
                    name: "add".to_string(),
                    desc: "(ILjava/lang/Object;)V".to_string(),
                    args: vec![recv, idx_expr, elem_expr],
                    return_type: JavaType::Void,
                });
            } else {
                let elem_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &obj_ty, state, pool);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Int);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Virtual,
                    owner: "java/util/ArrayList".to_string(),
                    name: "add".to_string(),
                    desc: "(Ljava/lang/Object;)Z".to_string(),
                    args: vec![recv, elem_expr],
                    return_type: JavaType::Boolean,
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            }
            return Ok(None);
        }

        if qn == "java.util.HashMap.putVal" {
            let map_ty = JavaType::Object("java/util/HashMap".to_string());
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let map_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &map_ty, state, pool);
            let key_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[2]), &obj_ty, state, pool);
            let val_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[3]), &obj_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Virtual,
                owner: "java/util/HashMap".to_string(),
                name: "put".to_string(),
                desc: "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;".to_string(),
                args: vec![map_expr, key_expr, val_expr],
                return_type: obj_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(obj_ty));
            return Ok(None);
        }

        if qn == "java.util.HashMap.getNode" {
            let map_ty = JavaType::Object("java/util/HashMap".to_string());
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let map_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &map_ty, state, pool);
            let key_expr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &obj_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Virtual,
                owner: "java/util/HashMap".to_string(),
                name: "get".to_string(),
                desc: "(Ljava/lang/Object;)Ljava/lang/Object;".to_string(),
                args: vec![map_expr, key_expr],
                return_type: obj_ty,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::MapValueProxy);
            return Ok(None);
        }

        if qn == "java.lang.reflect.Constructor.newInstanceWithCaller" {
            let ctor_ty = JavaType::Object("java/lang/reflect/Constructor".to_string());
            let obj_arr_ty =
                JavaType::Array(Box::new(JavaType::Object("java/lang/Object".to_string())));
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let recv =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &ctor_ty, state, pool);
            let args_arr =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &obj_arr_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Virtual,
                owner: "java/lang/reflect/Constructor".to_string(),
                name: "newInstance".to_string(),
                desc: "([Ljava/lang/Object;)Ljava/lang/Object;".to_string(),
                args: vec![recv, args_arr],
                return_type: obj_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(obj_ty));
            return Ok(None);
        }

        if qn == "java.awt.Container.addImpl" {
            let cont_ty = JavaType::Object("java/awt/Container".to_string());
            let comp_ty = JavaType::Object("java/awt/Component".to_string());
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let args = vec![
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &cont_ty, state, pool),
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &comp_ty, state, pool),
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[2]), &obj_ty, state, pool),
                Self::read_loc_as_int(MachineLoc::Reg(param_regs[3]), state, pool),
            ];
            stmts.push(JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/awt/Container".to_string(),
                name: "add".to_string(),
                desc: "(Ljava/awt/Component;Ljava/lang/Object;I)V".to_string(),
                args,
                return_type: JavaType::Void,
            });
            return Ok(None);
        }

        if qn == "java.lang.StringLatin1.equals" || qn == "java.lang.StringUTF16.equals" {
            let barr_ty = JavaType::Array(Box::new(JavaType::Byte));
            let a = Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &barr_ty, state, pool);
            let b = Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &barr_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Int);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Static,
                owner: "java/util/Arrays".to_string(),
                name: "equals".to_string(),
                desc: "([B[B)Z".to_string(),
                args: vec![a, b],
                return_type: JavaType::Boolean,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return Ok(None);
        }

        if qn == "java.lang.StringLatin1.replace" || qn == "java.lang.StringUTF16.replace" {
            *needs_jdk_bridge = true;
            let barr_ty = JavaType::Array(Box::new(JavaType::Byte));
            let str_ty = JavaType::Object("java/lang/String".to_string());
            let buf =
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &barr_ty, state, pool);
            let old_c = Self::read_loc_as_int(MachineLoc::Reg(param_regs[1]), state, pool);
            let new_c = Self::read_loc_as_int(MachineLoc::Reg(param_regs[2]), state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &str_ty);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Static,
                owner: "__g2b_rt/SvmJdkBridge".to_string(),
                name: "stringReplaceUtf16".to_string(),
                desc: "([BCC)Ljava/lang/String;".to_string(),
                args: vec![buf, old_c, new_c],
                return_type: str_ty.clone(),
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(str_ty));
            return Ok(None);
        }

        if qn == "java.lang.StringLatin1.compareTo" || qn == "java.lang.StringUTF16.compareTo" {
            let barr_ty = JavaType::Array(Box::new(JavaType::Byte));
            let a = Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &barr_ty, state, pool);
            let b = Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &barr_ty, state, pool);
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Int);
            stmts.push(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Static,
                owner: "java/util/Arrays".to_string(),
                name: "compare".to_string(),
                desc: "([B[B)I".to_string(),
                args: vec![a, b],
                return_type: JavaType::Int,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
            return Ok(None);
        }

        if qn == "java.lang.System.arraycopy"
            || qn == "com.oracle.svm.core.snippets.SubstrateArraycopySnippets.doArraycopy"
            || qn.contains("ArraycopySnippets.doArraycopy")
        {
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let args = vec![
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &obj_ty, state, pool),
                Self::read_loc_as_int(MachineLoc::Reg(param_regs[1]), state, pool),
                Self::read_loc_with_type(MachineLoc::Reg(param_regs[2]), &obj_ty, state, pool),
                Self::read_loc_as_int(MachineLoc::Reg(param_regs[3]), state, pool),
                Self::read_loc_as_int(MachineLoc::Reg(param_regs[4]), state, pool),
            ];
            stmts.push(JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Static,
                owner: "java/lang/System".to_string(),
                name: "arraycopy".to_string(),
                desc: "(Ljava/lang/Object;ILjava/lang/Object;II)V".to_string(),
                args,
                return_type: JavaType::Void,
            });
            return Ok(None);
        }

        if let Some(jsig) = Self::resolve_catalog_call(callee, *target, state, m4_ctx, abi) {
            let mut args = Vec::new();
            if !jsig.is_static() {
                let recv = Self::read_loc_with_type(
                    MachineLoc::Reg(param_regs[0]),
                    &JavaType::Object(jsig.get_owner().to_string()),
                    state,
                    pool,
                );
                args.push(recv);
            }
            let mut int_idx = if jsig.is_static() { 0 } else { 1 };
            let mut fp_idx = 0usize;
            for pty in jsig.get_params() {
                if matches!(pty, JavaType::Float | JavaType::Double) {
                    let expr = if let Some(&freg) = fp_regs.get(fp_idx) {
                        fp_idx += 1;
                        Self::read_loc_fp(
                            MachineLoc::Reg(freg),
                            *pty == JavaType::Double,
                            state,
                            pool,
                        )
                    } else {
                        JirExpr::ConstDouble(0.0)
                    };
                    args.push(expr);
                } else {
                    let expr = Self::read_call_arg(int_idx, pty, param_regs, state, pool);
                    int_idx += 1;
                    args.push(expr);
                }
            }
            let kind = jsig.invoke_kind();
            let rty = jsig.get_return_type();
            let dst = if *rty == JavaType::Void {
                None
            } else {
                let rreg = if matches!(rty, JavaType::Float | JavaType::Double) {
                    fp_ret_reg
                } else {
                    ret_reg
                };
                let id = pool.get_or_alloc(MachineLoc::Reg(rreg), rty);
                state.insert(MachineLoc::Reg(rreg), Self::java_type_to_abstract(rty));
                Some(id)
            };
            stmts.push(JirStmt::Invoke {
                dst,
                kind,
                owner: jsig.get_owner().to_string(),
                name: jsig.get_name().to_string(),
                desc: jsig.get_descriptor().to_string(),
                args,
                return_type: rty.clone(),
            });
            return Ok(None);
        }

        // Super constructor calls are handled by the emitted application constructor.
        if mname == "<init>"
            && (m4_ctx.jdk.contains_class(cls)
                || cls.starts_with("java.")
                || cls.starts_with("javax."))
        {
            return Ok(None);
        }

        let msg = format!(
            "unmapped runtime/JDK call '{}' at 0x{:x}",
            qn,
            ins.get_address()
        );
        if options.is_strict() {
            return Err(IrError::StrictLift {
                method: method.get_qualified_name(),
                va: ins.get_address(),
                reason: msg,
            });
        }
        diagnostics.push(LiftDiagnostic::new(
            method.get_qualified_name(),
            ins.get_address(),
            "warning".to_string(),
            msg,
        ));
        if cls == "com.oracle.svm.core.code.FactoryMethodHolder" {
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &obj_ty);
            stmts.push(JirStmt::Assign {
                dst,
                expr: JirExpr::ConstNull,
            });
            state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Null);
        }
        Ok(None)
    }

    fn lift_string_concat_helper(
        mname: &str,
        param_regs: &[RegId],
        ret_reg: RegId,
        state: &mut AbstractState,
        pool: &mut LocalPool,
        stmts: &mut Vec<JirStmt>,
        needs_jdk_bridge: &mut bool,
    ) -> bool {
        let str_ty = JavaType::Object("java/lang/String".to_string());
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        let barr_ty = JavaType::Array(Box::new(JavaType::Byte));
        match mname {
            "mix" => {
                *needs_jdk_bridge = true;
                let lc = Self::read_loc_numeric(MachineLoc::Reg(param_regs[0]), true, state, pool);
                let val_str = Self::coerce_reg_to_string(param_regs[1], state, pool, stmts);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Long);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "concatMix".to_string(),
                    desc: "(JLjava/lang/String;)J".to_string(),
                    args: vec![lc, val_str],
                    return_type: JavaType::Long,
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
                true
            }
            "a" => {
                let arg1_is_arr = state
                    .get(&MachineLoc::Reg(param_regs[1]))
                    .is_some_and(|v| v.is_ref_like());
                if !arg1_is_arr {
                    let lc =
                        Self::read_loc_numeric(MachineLoc::Reg(param_regs[0]), true, state, pool);
                    let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Long);
                    stmts.push(JirStmt::Assign { dst, expr: lc });
                    state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
                    return true;
                }
                *needs_jdk_bridge = true;
                let ic = Self::read_loc_numeric(MachineLoc::Reg(param_regs[0]), true, state, pool);
                let buf =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &barr_ty, state, pool);
                let val_str = Self::coerce_reg_to_string(param_regs[2], state, pool, stmts);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Long);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "concatPrepend".to_string(),
                    desc: "(J[BLjava/lang/String;Ljava/lang/String;)J".to_string(),
                    args: vec![ic, buf, val_str, JirExpr::ConstNull],
                    return_type: JavaType::Long,
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
                true
            }
            "prepend" => {
                *needs_jdk_bridge = true;
                let ic = Self::read_loc_numeric(MachineLoc::Reg(param_regs[0]), true, state, pool);
                let buf =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &barr_ty, state, pool);
                let val_str = Self::coerce_reg_to_string(param_regs[2], state, pool, stmts);
                let prefix_expr = if state
                    .get(&MachineLoc::Reg(param_regs[3]))
                    .is_some_and(|v| v.is_ref_like())
                {
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[3]), &str_ty, state, pool)
                } else {
                    JirExpr::ConstNull
                };
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Long);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "concatPrepend".to_string(),
                    desc: "(J[BLjava/lang/String;Ljava/lang/String;)J".to_string(),
                    args: vec![ic, buf, val_str, prefix_expr],
                    return_type: JavaType::Long,
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Long);
                true
            }
            "newString" => {
                *needs_jdk_bridge = true;
                let buf =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &barr_ty, state, pool);
                let ic = Self::read_loc_numeric(MachineLoc::Reg(param_regs[1]), true, state, pool);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &str_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "concatNewString".to_string(),
                    desc: "([BJ)Ljava/lang/String;".to_string(),
                    args: vec![buf, ic],
                    return_type: str_ty.clone(),
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(str_ty));
                true
            }
            "newArray" => {
                *needs_jdk_bridge = true;
                let ic = Self::read_loc_numeric(MachineLoc::Reg(param_regs[0]), true, state, pool);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &barr_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "concatNewArray".to_string(),
                    desc: "(J)[B".to_string(),
                    args: vec![ic],
                    return_type: barr_ty.clone(),
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(barr_ty));
                true
            }
            "newArrayWithSuffix" => {
                *needs_jdk_bridge = true;
                let suf =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &str_ty, state, pool);
                let ic = Self::read_loc_numeric(MachineLoc::Reg(param_regs[1]), true, state, pool);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &barr_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "concatNewArrayWithSuffix".to_string(),
                    desc: "(Ljava/lang/String;J)[B".to_string(),
                    args: vec![suf, ic],
                    return_type: barr_ty.clone(),
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(barr_ty));
                true
            }
            "simpleConcat" => {
                *needs_jdk_bridge = true;
                let a =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &obj_ty, state, pool);
                let b =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[1]), &obj_ty, state, pool);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &str_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "simpleConcat".to_string(),
                    desc: "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/String;".to_string(),
                    args: vec![a, b],
                    return_type: str_ty.clone(),
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(str_ty));
                true
            }
            "newStringOf" | "stringOf" => {
                let a =
                    Self::read_loc_with_type(MachineLoc::Reg(param_regs[0]), &obj_ty, state, pool);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &str_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "java/lang/String".to_string(),
                    name: "valueOf".to_string(),
                    desc: "(Ljava/lang/Object;)Ljava/lang/String;".to_string(),
                    args: vec![a],
                    return_type: str_ty.clone(),
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Ref(str_ty));
                true
            }
            "stringSize" => {
                let s_expr = Self::coerce_reg_to_string(param_regs[0], state, pool, stmts);
                let dst = pool.get_or_alloc(MachineLoc::Reg(ret_reg), &JavaType::Int);
                stmts.push(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Virtual,
                    owner: "java/lang/String".to_string(),
                    name: "length".to_string(),
                    desc: "()I".to_string(),
                    args: vec![s_expr],
                    return_type: JavaType::Int,
                });
                state.insert(MachineLoc::Reg(ret_reg), AbstractVal::Int);
                true
            }
            _ => false,
        }
    }

    fn coerce_reg_to_string(
        reg: RegId,
        state: &AbstractState,
        pool: &mut LocalPool,
        stmts: &mut Vec<JirStmt>,
    ) -> JirExpr {
        let str_ty = JavaType::Object("java/lang/String".to_string());
        match state.get(&MachineLoc::Reg(reg)) {
            Some(AbstractVal::HeapString(s)) => JirExpr::ConstString(s.clone()),
            Some(AbstractVal::Ref(JavaType::Object(c))) if c == "java/lang/String" => {
                Self::read_loc_with_type(MachineLoc::Reg(reg), &str_ty, state, pool)
            }
            Some(AbstractVal::Long) => {
                let v = Self::read_loc_numeric(MachineLoc::Reg(reg), true, state, pool);
                let tmp = pool.alloc_temp(&str_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(tmp),
                    kind: InvokeKind::Static,
                    owner: "java/lang/String".to_string(),
                    name: "valueOf".to_string(),
                    desc: "(J)Ljava/lang/String;".to_string(),
                    args: vec![v],
                    return_type: str_ty.clone(),
                });
                JirExpr::Local(tmp, str_ty)
            }
            Some(AbstractVal::Int) => {
                let v = Self::read_loc_as_int(MachineLoc::Reg(reg), state, pool);
                let tmp = pool.alloc_temp(&str_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(tmp),
                    kind: InvokeKind::Static,
                    owner: "java/lang/String".to_string(),
                    name: "valueOf".to_string(),
                    desc: "(I)Ljava/lang/String;".to_string(),
                    args: vec![v],
                    return_type: str_ty.clone(),
                });
                JirExpr::Local(tmp, str_ty)
            }
            _ => {
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                let v = Self::read_loc_with_type(MachineLoc::Reg(reg), &obj_ty, state, pool);
                let tmp = pool.alloc_temp(&str_ty);
                stmts.push(JirStmt::Invoke {
                    dst: Some(tmp),
                    kind: InvokeKind::Static,
                    owner: "java/lang/String".to_string(),
                    name: "valueOf".to_string(),
                    desc: "(Ljava/lang/Object;)Ljava/lang/String;".to_string(),
                    args: vec![v],
                    return_type: str_ty.clone(),
                });
                JirExpr::Local(tmp, str_ty)
            }
        }
    }

    fn extract_sboutlining_recipe(qname: &str) -> Option<&str> {
        if !qname.contains("sboutlining.") {
            return None;
        }
        let start = qname.find(".String(")? + ".String(".len();
        let end = qname[start..].find(')')? + start;
        Some(&qname[start..end])
    }

    fn read_call_arg(
        arg_idx: usize,
        pty: &JavaType,
        param_regs: &[RegId],
        state: &AbstractState,
        pool: &mut LocalPool,
    ) -> JirExpr {
        if arg_idx < param_regs.len() {
            Self::read_loc_with_type(MachineLoc::Reg(param_regs[arg_idx]), pty, state, pool)
        } else {
            let base = if state.contains_key(&MachineLoc::Stack(0)) {
                0i64
            } else {
                8i64
            };
            let slot = base + ((arg_idx - param_regs.len()) as i64) * 8;
            Self::read_loc_with_type(MachineLoc::Stack(slot), pty, state, pool)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_mem_load(
        image: &dyn BinaryImage,
        m: &MemOperand,
        dst_width_bits: u16,
        sign_kind: MemSignKind,
        owner_internal: &str,
        state: &AbstractState,
        cur_fields: &FieldTypes,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        pool: &mut LocalPool,
        fields: &mut MethodFields<'_>,
        needs_jdk_bridge: &mut bool,
    ) -> (Option<JirExpr>, AbstractVal) {
        if m.get_base() == Some(RegId::Rip) {
            let va = m.get_displacement() as u64;
            if m.get_size_bytes() == 8 {
                if let Ok(b) = image.read_bytes_at_va(va, 8) {
                    let v = i64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
                    return (Some(JirExpr::ConstLong(v)), AbstractVal::Long);
                }
            } else if let Ok(b) = image.read_bytes_at_va(va, 4) {
                let v = i32::from_le_bytes([b[0], b[1], b[2], b[3]]);
                return (Some(JirExpr::ConstInt(v)), AbstractVal::Int);
            }
            return (Some(JirExpr::ConstInt(0)), AbstractVal::Int);
        }

        let heap_reg = abi.get_heap_base_register();
        if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() {
            let loc = MachineLoc::Stack(m.get_displacement());
            let av = state.get(&loc).cloned().unwrap_or(if dst_width_bits == 64 {
                AbstractVal::Long
            } else {
                AbstractVal::Int
            });
            if matches!(
                av,
                AbstractVal::StaticPrimBase(_)
                    | AbstractVal::StaticObjBase(_)
                    | AbstractVal::ClassInitInfo
                    | AbstractVal::ObjectHubOf { .. }
                    | AbstractVal::ObjectTypeIdOf { .. }
                    | AbstractVal::ObjectTypeIdOffset { .. }
                    | AbstractVal::VtableTarget { .. }
            ) {
                return (None, av);
            }
            let ty = av.to_java_type().unwrap_or(if dst_width_bits == 64 {
                JavaType::Long
            } else {
                JavaType::Int
            });
            let expr = Self::read_loc_with_type(loc, &ty, state, pool);
            return (Some(expr), av);
        }

        if m.get_base() == Some(heap_reg)
            && m.get_scale() == 8
            && let Some(idx_reg) = m.get_index()
            && let Some(AbstractVal::ObjectHubOf {
                source_loc,
                source_type,
            }) = state.get(&MachineLoc::Reg(idx_reg))
        {
            let d = m.get_displacement();
            if (8..0x1e).contains(&d) && (d - 8) % 2 == 0 && m.get_size_bytes() == 2 {
                return (
                    None,
                    AbstractVal::ObjectTypeIdOf {
                        source_loc: *source_loc,
                        source_type: source_type.clone(),
                        slot_off: d as u16,
                    },
                );
            }
            let vtable_base = meta.get_vtable_base_offset() as i64;
            if m.get_displacement() >= vtable_base && (m.get_displacement() - vtable_base) % 8 == 0
            {
                let cur_recv_ty = state
                    .get(source_loc)
                    .and_then(|v| v.to_java_type())
                    .filter(|t| {
                        t.is_reference()
                            && *t != JavaType::Null
                            && *t != JavaType::Object("java/lang/Object".to_string())
                    })
                    .unwrap_or_else(|| source_type.clone());
                return (
                    None,
                    AbstractVal::VtableTarget {
                        receiver_type: cur_recv_ty,
                        vtable_slot: ((m.get_displacement() - vtable_base) / 8) as usize,
                    },
                );
            }
        }

        let (obj_reg, idx_reg, scale, disp) =
            if m.get_base() == Some(heap_reg) && m.get_scale() == 8 {
                (m.get_index(), None, 1u8, m.get_displacement())
            } else {
                (
                    m.get_base(),
                    m.get_index(),
                    m.get_scale(),
                    m.get_displacement(),
                )
            };

        let Some(base_reg) = obj_reg else {
            return (Some(JirExpr::ConstInt(0)), AbstractVal::Int);
        };
        let base_av = state
            .get(&MachineLoc::Reg(base_reg))
            .cloned()
            .unwrap_or(AbstractVal::Uninit);

        if disp == 0
            && idx_reg.is_none()
            && m.get_size_bytes() == 4
            && let Some(ty) = base_av.to_java_type()
            && ty.is_reference()
        {
            return (
                None,
                AbstractVal::ObjectHubOf {
                    source_loc: MachineLoc::Reg(base_reg),
                    source_type: ty,
                },
            );
        }

        match base_av {
            AbstractVal::ClassInitInfo => (Some(JirExpr::ConstInt(0)), AbstractVal::Int),
            AbstractVal::StaticPrimBase(heap_arr_off) => {
                let ty = if m.get_size_bytes() == 8 {
                    JavaType::Long
                } else {
                    JavaType::Int
                };
                let host = meta
                    .get_main_class()
                    .map(sanitize_internal_name)
                    .unwrap_or_else(|| owner_internal.to_string());
                let (name, desc) = fields.register_static_prim(
                    &host,
                    heap_arr_off,
                    disp as usize,
                    ty.clone(),
                    meta,
                );
                let av = if ty == JavaType::Long {
                    AbstractVal::Long
                } else {
                    AbstractVal::Int
                };
                (
                    Some(JirExpr::LoadStatic {
                        owner: host,
                        name,
                        desc,
                        java_type: ty,
                    }),
                    av,
                )
            }
            AbstractVal::StaticObjBase(heap_arr_off) => {
                let StaticObjectInfo {
                    initial,
                    stream,
                    ty,
                } = Self::static_object_info(
                    heap_arr_off,
                    m,
                    idx_reg.is_none(),
                    meta,
                    fields.skeleton,
                );
                if let Some(stream) = stream {
                    return (Some(stream.load()), AbstractVal::Ref(ty));
                }
                let host = meta
                    .get_main_class()
                    .map(sanitize_internal_name)
                    .unwrap_or_else(|| owner_internal.to_string());
                let (name, desc) = fields.register_static_obj(&host, initial, disp as usize, meta);
                (
                    Some(JirExpr::LoadStatic {
                        owner: host,
                        name,
                        desc,
                        java_type: ty.clone(),
                    }),
                    AbstractVal::Ref(ty),
                )
            }
            AbstractVal::MapValueProxy => {
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                let expr =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &obj_ty, state, pool);
                (Some(expr), AbstractVal::Ref(obj_ty))
            }
            ref av if av.has_string_layout() => {
                if idx_reg.is_none()
                    && m.get_size_bytes() == 4
                    && disp == meta.get_heap().get_string_value_offset() as i64
                {
                    *needs_jdk_bridge = true;
                    let str_expr = Self::read_loc_with_type(
                        MachineLoc::Reg(base_reg),
                        &JavaType::Object("java/lang/String".to_string()),
                        state,
                        pool,
                    );
                    (
                        Some(JirExpr::StringUtf16Bytes(Box::new(str_expr))),
                        AbstractVal::StringBytesView,
                    )
                } else if idx_reg.is_none()
                    && disp == meta.get_heap().get_string_coder_offset() as i64
                {
                    (Some(JirExpr::ConstInt(1)), AbstractVal::Int)
                } else {
                    (Some(JirExpr::ConstInt(0)), AbstractVal::Int)
                }
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) if cls == "java/lang/Integer" => {
                let int_obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/lang/Integer".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(int_obj),
                        owner: "java/lang/Integer".to_string(),
                        name: "__intValue".to_string(),
                        desc: "()I".to_string(),
                        java_type: JavaType::Int,
                    }),
                    AbstractVal::Int,
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) if cls == "java/lang/Long" => {
                let obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/lang/Long".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(obj),
                        owner: "java/lang/Long".to_string(),
                        name: "__longValue".to_string(),
                        desc: "()J".to_string(),
                        java_type: JavaType::Long,
                    }),
                    AbstractVal::Long,
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) if cls == "java/lang/Double" => {
                let obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/lang/Double".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(obj),
                        owner: "java/lang/Double".to_string(),
                        name: "__doubleValue".to_string(),
                        desc: "()D".to_string(),
                        java_type: JavaType::Double,
                    }),
                    AbstractVal::Double,
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) if cls == "java/lang/Float" => {
                let obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/lang/Float".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(obj),
                        owner: "java/lang/Float".to_string(),
                        name: "__floatValue".to_string(),
                        desc: "()F".to_string(),
                        java_type: JavaType::Float,
                    }),
                    AbstractVal::Float,
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls))
                if cls == "java/util/ArrayList" =>
            {
                let list_ty = JavaType::Object("java/util/ArrayList".to_string());
                let list_obj =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &list_ty, state, pool);
                if disp == 8 {
                    (Some(list_obj), AbstractVal::ArrayListElementsView)
                } else if disp == 12 {
                    (
                        Some(JirExpr::LoadField {
                            object: Box::new(list_obj),
                            owner: "java/util/ArrayList".to_string(),
                            name: "__size".to_string(),
                            desc: "()I".to_string(),
                            java_type: JavaType::Int,
                        }),
                        AbstractVal::Int,
                    )
                } else {
                    (Some(JirExpr::ConstInt(0)), AbstractVal::Int)
                }
            }
            AbstractVal::ArrayListElementsView => {
                let list_ty = JavaType::Object("java/util/ArrayList".to_string());
                let list_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &list_ty, state, pool);
                if disp == 4 && idx_reg.is_none() {
                    return (Some(JirExpr::ConstInt(0x3fff_ffff)), AbstractVal::Int);
                }
                let raw_idx = match idx_reg {
                    Some(ir) => Self::read_loc_as_int(MachineLoc::Reg(ir), state, pool),
                    None => JirExpr::ConstInt(((disp - 8) / 4).max(0) as i32),
                };
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                (
                    Some(JirExpr::LoadArray {
                        array: Box::new(list_expr),
                        index: Box::new(raw_idx),
                        elem_type: obj_ty.clone(),
                    }),
                    AbstractVal::Ref(obj_ty),
                )
            }
            AbstractVal::ArrayListItrProxy => {
                let it_ty = JavaType::Object("java/util/Iterator".to_string());
                let it_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &it_ty, state, pool);
                if disp == 4 {
                    (Some(it_expr), AbstractVal::ItrHasNextView)
                } else if disp == 8 {
                    (
                        Some(JirExpr::LoadField {
                            object: Box::new(it_expr),
                            owner: "java/util/Iterator".to_string(),
                            name: "__hasNext".to_string(),
                            desc: "()Z".to_string(),
                            java_type: JavaType::Int,
                        }),
                        AbstractVal::Int,
                    )
                } else {
                    (Some(JirExpr::ConstInt(0)), AbstractVal::Int)
                }
            }
            AbstractVal::ItrHasNextView => (Some(JirExpr::ConstInt(0)), AbstractVal::Int),
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls))
                if cls == "java/util/HashMap" =>
            {
                if disp == 0x18 {
                    let map_obj = Self::read_loc_with_type(
                        MachineLoc::Reg(base_reg),
                        &JavaType::Object("java/util/HashMap".to_string()),
                        state,
                        pool,
                    );
                    (
                        Some(JirExpr::LoadField {
                            object: Box::new(map_obj),
                            owner: "java/util/HashMap".to_string(),
                            name: "__size".to_string(),
                            desc: "()I".to_string(),
                            java_type: JavaType::Int,
                        }),
                        AbstractVal::Int,
                    )
                } else {
                    (Some(JirExpr::ConstInt(0)), AbstractVal::Int)
                }
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicLong" =>
            {
                let obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/util/concurrent/atomic/AtomicLong".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(obj),
                        owner: "java/util/concurrent/atomic/AtomicLong".to_string(),
                        name: "__get".to_string(),
                        desc: "()J".to_string(),
                        java_type: JavaType::Long,
                    }),
                    AbstractVal::Long,
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicInteger" =>
            {
                let obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/util/concurrent/atomic/AtomicInteger".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(obj),
                        owner: "java/util/concurrent/atomic/AtomicInteger".to_string(),
                        name: "__get".to_string(),
                        desc: "()I".to_string(),
                        java_type: JavaType::Int,
                    }),
                    AbstractVal::Int,
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicBoolean" =>
            {
                let obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/util/concurrent/atomic/AtomicBoolean".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(obj),
                        owner: "java/util/concurrent/atomic/AtomicBoolean".to_string(),
                        name: "__get".to_string(),
                        desc: "()Z".to_string(),
                        java_type: JavaType::Int,
                    }),
                    AbstractVal::Int,
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicReference" =>
            {
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                let obj = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object("java/util/concurrent/atomic/AtomicReference".to_string()),
                    state,
                    pool,
                );
                (
                    Some(JirExpr::LoadField {
                        object: Box::new(obj),
                        owner: "java/util/concurrent/atomic/AtomicReference".to_string(),
                        name: "__get".to_string(),
                        desc: "()Ljava/lang/Object;".to_string(),
                        java_type: obj_ty.clone(),
                    }),
                    AbstractVal::Ref(obj_ty),
                )
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls))
                if cls == "java/lang/Object" =>
            {
                (Some(JirExpr::ConstInt(0)), AbstractVal::Int)
            }
            AbstractVal::StringBytesView => {
                let arr_ty = JavaType::Array(Box::new(JavaType::Byte));
                let arr_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &arr_ty, state, pool);
                if disp == 4 && idx_reg.is_none() {
                    return (
                        Some(JirExpr::ArrayLength(Box::new(arr_expr))),
                        AbstractVal::Int,
                    );
                }
                let raw_idx = match idx_reg {
                    Some(ir) => Self::read_loc_as_int(MachineLoc::Reg(ir), state, pool),
                    None => JirExpr::ConstInt(0),
                };
                if m.get_size_bytes() == 2 {
                    *needs_jdk_bridge = true;
                    let byte_idx = if scale == 2 {
                        JirExpr::Binary {
                            op: BinaryOp::Shl,
                            lhs: Box::new(raw_idx),
                            rhs: Box::new(JirExpr::ConstInt(1)),
                            java_type: JavaType::Int,
                        }
                    } else {
                        raw_idx
                    };
                    let adjusted = if disp > 8 {
                        JirExpr::Binary {
                            op: BinaryOp::Add,
                            lhs: Box::new(byte_idx),
                            rhs: Box::new(JirExpr::ConstInt((disp - 8) as i32)),
                            java_type: JavaType::Int,
                        }
                    } else {
                        byte_idx
                    };
                    return (
                        Some(JirExpr::LoadUtf16CharLE {
                            byte_array: Box::new(arr_expr),
                            byte_index: Box::new(adjusted),
                        }),
                        AbstractVal::Int,
                    );
                }
                let adjusted = if disp > 8 {
                    JirExpr::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(raw_idx),
                        rhs: Box::new(JirExpr::ConstInt((disp - 8) as i32)),
                        java_type: JavaType::Int,
                    }
                } else {
                    raw_idx
                };
                let loaded = JirExpr::LoadArray {
                    array: Box::new(arr_expr),
                    index: Box::new(adjusted),
                    elem_type: JavaType::Byte,
                };
                let final_expr = if sign_kind == MemSignKind::ZeroExtend {
                    JirExpr::Binary {
                        op: BinaryOp::And,
                        lhs: Box::new(loaded),
                        rhs: Box::new(JirExpr::ConstInt(0xff)),
                        java_type: JavaType::Int,
                    }
                } else {
                    loaded
                };
                (Some(final_expr), AbstractVal::Int)
            }
            AbstractVal::Ref(JavaType::Array(elem))
            | AbstractVal::HeapHydrated(_, JavaType::Array(elem)) => {
                let arr_ty = JavaType::Array(elem.clone());
                let arr_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &arr_ty, state, pool);
                if disp == 4 && idx_reg.is_none() {
                    return (
                        Some(JirExpr::ArrayLength(Box::new(arr_expr))),
                        AbstractVal::Int,
                    );
                }
                if *elem == JavaType::Byte && m.get_size_bytes() == 2 {
                    *needs_jdk_bridge = true;
                    let raw_idx = match idx_reg {
                        Some(ir) => Self::read_loc_as_int(MachineLoc::Reg(ir), state, pool),
                        None => JirExpr::ConstInt(0),
                    };
                    let byte_idx = if scale == 2 {
                        JirExpr::Binary {
                            op: BinaryOp::Shl,
                            lhs: Box::new(raw_idx),
                            rhs: Box::new(JirExpr::ConstInt(1)),
                            java_type: JavaType::Int,
                        }
                    } else {
                        raw_idx
                    };
                    let adjusted = if disp > 8 {
                        JirExpr::Binary {
                            op: BinaryOp::Add,
                            lhs: Box::new(byte_idx),
                            rhs: Box::new(JirExpr::ConstInt((disp - 8) as i32)),
                            java_type: JavaType::Int,
                        }
                    } else {
                        byte_idx
                    };
                    return (
                        Some(JirExpr::LoadUtf16CharLE {
                            byte_array: Box::new(arr_expr),
                            byte_index: Box::new(adjusted),
                        }),
                        AbstractVal::Int,
                    );
                }
                let elem_scale = match *elem {
                    JavaType::Boolean | JavaType::Byte => 1i64,
                    JavaType::Char | JavaType::Short => 2i64,
                    JavaType::Long | JavaType::Double => 8i64,
                    _ => 4i64,
                };
                let raw_idx = match idx_reg {
                    Some(ir) => Self::read_loc_as_int(MachineLoc::Reg(ir), state, pool),
                    None => JirExpr::ConstInt(((disp - 8) / elem_scale) as i32),
                };
                let loaded = JirExpr::LoadArray {
                    array: Box::new(arr_expr),
                    index: Box::new(raw_idx),
                    elem_type: (*elem).clone(),
                };
                let final_expr = if sign_kind == MemSignKind::ZeroExtend && *elem == JavaType::Byte
                {
                    JirExpr::Binary {
                        op: BinaryOp::And,
                        lhs: Box::new(loaded),
                        rhs: Box::new(JirExpr::ConstInt(0xff)),
                        java_type: JavaType::Int,
                    }
                } else {
                    loaded
                };
                let av = Self::java_type_to_abstract(&elem);
                (Some(final_expr), av)
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
            | AbstractVal::HeapHydrated(_, JavaType::Object(ref cls)) => {
                let off = disp as usize;
                if idx_reg.is_none()
                    && off == 4
                    && fields.skeleton.is_swing_subtype(cls, SWING_EVENT_OBJECT)
                {
                    let cls_ty = JavaType::Object(cls.clone());
                    let obj_ty = JavaType::Object("java/lang/Object".to_string());
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(JirExpr::LoadField {
                            object: Box::new(obj_expr),
                            owner: "java/util/EventObject".to_string(),
                            name: "__getSource".to_string(),
                            desc: "()Ljava/lang/Object;".to_string(),
                            java_type: obj_ty.clone(),
                        }),
                        AbstractVal::Ref(obj_ty),
                    );
                }
                if idx_reg.is_none()
                    && ((off == 0x150 && fields.skeleton.is_swing_subtype(cls, SWING_JFRAME))
                        || (off == 0x154 && fields.skeleton.is_swing_subtype(cls, SWING_JDIALOG)))
                {
                    let cls_ty = JavaType::Object(cls.clone());
                    let owner_jdk = if off == 0x150 {
                        "javax/swing/JFrame"
                    } else {
                        "javax/swing/JDialog"
                    };
                    let rp_ty = JavaType::Object("javax/swing/JRootPane".to_string());
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(JirExpr::LoadField {
                            object: Box::new(obj_expr),
                            owner: owner_jdk.to_string(),
                            name: "__getRootPane".to_string(),
                            desc: "()Ljavax/swing/JRootPane;".to_string(),
                            java_type: rp_ty.clone(),
                        }),
                        AbstractVal::Ref(rp_ty),
                    );
                }
                if idx_reg.is_none()
                    && off == 0x13c
                    && fields.skeleton.is_swing_subtype(cls, SWING_JROOT_PANE)
                {
                    let cls_ty = JavaType::Object(cls.clone());
                    let cont_ty = JavaType::Object("java/awt/Container".to_string());
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(JirExpr::LoadField {
                            object: Box::new(obj_expr),
                            owner: "javax/swing/JRootPane".to_string(),
                            name: "__getContentPane".to_string(),
                            desc: "()Ljava/awt/Container;".to_string(),
                            java_type: cont_ty.clone(),
                        }),
                        AbstractVal::Ref(cont_ty),
                    );
                }
                if idx_reg.is_none()
                    && off == 0x08
                    && fields.skeleton.is_swing_subtype(cls, SWING_COMPONENT)
                {
                    let cls_ty = JavaType::Object(cls.clone());
                    let cont_ty = JavaType::Object("java/awt/Container".to_string());
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(JirExpr::LoadField {
                            object: Box::new(obj_expr),
                            owner: "java/awt/Component".to_string(),
                            name: "__getParent".to_string(),
                            desc: "()Ljava/awt/Container;".to_string(),
                            java_type: cont_ty.clone(),
                        }),
                        AbstractVal::Ref(cont_ty),
                    );
                }
                if idx_reg.is_none()
                    && off == 0x18
                    && fields.skeleton.is_swing_subtype(cls, SWING_COMPONENT)
                {
                    let cls_ty = JavaType::Object(cls.clone());
                    let font_ty = JavaType::Object("java/awt/Font".to_string());
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(JirExpr::LoadField {
                            object: Box::new(obj_expr),
                            owner: "java/awt/Component".to_string(),
                            name: "__getFont".to_string(),
                            desc: "()Ljava/awt/Font;".to_string(),
                            java_type: font_ty.clone(),
                        }),
                        AbstractVal::Ref(font_ty),
                    );
                }
                if idx_reg.is_none()
                    && off == 0xf4
                    && fields.skeleton.is_swing_subtype(cls, SWING_JCOMPONENT)
                {
                    let cls_ty = JavaType::Object(cls.clone());
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(obj_expr),
                        AbstractVal::JComponentListenerListView(cls_ty),
                    );
                }
                if idx_reg.is_none()
                    && off == 0xad
                    && m.get_size_bytes() == 1
                    && fields.skeleton.is_swing_subtype(cls, SWING_COMPONENT)
                {
                    let cls_ty = JavaType::Object(cls.clone());
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(JirExpr::LoadField {
                            object: Box::new(obj_expr),
                            owner: "java/awt/Component".to_string(),
                            name: "__isVisible".to_string(),
                            desc: "()Z".to_string(),
                            java_type: JavaType::Int,
                        }),
                        AbstractVal::Int,
                    );
                }
                if cls == "java/lang/Object"
                    && disp >= 8
                    && let Some(index) = idx_reg
                {
                    let elem_ty = match scale {
                        1 => JavaType::Byte,
                        2 => JavaType::Char,
                        8 => JavaType::Long,
                        _ => JavaType::Object("java/lang/Object".to_string()),
                    };
                    let arr_ty = JavaType::Array(Box::new(elem_ty.clone()));
                    let obj_expr = Self::read_loc_with_type(
                        MachineLoc::Reg(base_reg),
                        &JavaType::Object("java/lang/Object".to_string()),
                        state,
                        pool,
                    );
                    let arr_expr = JirExpr::CheckCast {
                        expr: Box::new(obj_expr),
                        class_name: arr_ty.get_internal_name(),
                        java_type: arr_ty,
                    };
                    let raw_idx = Self::read_loc_as_int(MachineLoc::Reg(index), state, pool);
                    let loaded = JirExpr::LoadArray {
                        array: Box::new(arr_expr),
                        index: Box::new(raw_idx),
                        elem_type: elem_ty.clone(),
                    };
                    let av = Self::java_type_to_abstract(&elem_ty);
                    return (Some(loaded), av);
                }
                if idx_reg.is_none() && cls == "java/awt/Dimension" && (off == 4 || off == 8) {
                    let cls_ty = JavaType::Object(cls.clone());
                    let fname = if off == 4 { "width" } else { "height" };
                    let obj_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cls_ty, state, pool);
                    return (
                        Some(JirExpr::LoadField {
                            object: Box::new(obj_expr),
                            owner: "java/awt/Dimension".to_string(),
                            name: fname.to_string(),
                            desc: "I".to_string(),
                            java_type: JavaType::Int,
                        }),
                        AbstractVal::Int,
                    );
                }
                let known_ref = fields.skeleton.is_known_reference_offset(cls, off);
                let seeded_ref = fields.skeleton.get_seeded_ref_field(cls, off).cloned();
                let is_ref_load =
                    (known_ref == Some(true) || seeded_ref.is_some()) && m.get_size_bytes() == 4;
                let existing_ty = fields.get_instance_field_type(cls, off).cloned();
                let fty = if is_ref_load {
                    JavaType::Object("java/lang/Object".to_string())
                } else {
                    fields.record_prim_load(cls, off, m.get_size_bytes(), sign_kind);
                    existing_ty.unwrap_or_else(|| {
                        if m.get_size_bytes() == 8 {
                            JavaType::Long
                        } else {
                            JavaType::Int
                        }
                    })
                };
                let (name, desc) = fields.register_instance_field(cls, off, fty.clone());
                let actual_ty = JavaType::from_descriptor(&desc);
                let obj_expr = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object(cls.clone()),
                    state,
                    pool,
                );
                let load_expr = JirExpr::LoadField {
                    object: Box::new(obj_expr),
                    owner: cls.clone(),
                    name,
                    desc,
                    java_type: actual_ty.clone(),
                };
                if is_ref_load
                    && let Some(narrow_ty) =
                        cur_fields.get(&(cls.clone(), off)).or(seeded_ref.as_ref())
                    && narrow_ty != &actual_ty
                {
                    return (
                        Some(JirExpr::CheckCast {
                            expr: Box::new(load_expr),
                            class_name: narrow_ty.get_internal_name(),
                            java_type: narrow_ty.clone(),
                        }),
                        AbstractVal::Ref(narrow_ty.clone()),
                    );
                }
                let av = Self::java_type_to_abstract(&actual_ty);
                (Some(load_expr), av)
            }
            _ => (Some(JirExpr::ConstInt(0)), AbstractVal::Int),
        }
    }

    fn lift_stack_store(
        mem: &MemOperand,
        src: Operand,
        state: &mut AbstractState,
        abi: &dyn TargetAbi,
        pool: &mut LocalPool,
    ) -> Option<JirStmt> {
        let slot = MachineLoc::Stack(mem.get_displacement());
        let (ty, expr) = match src {
            Operand::Reg { reg, width_bits } => {
                // A full-width store of the heap base clears a decoded
                // reference. Assign null to that same typed local so that a
                // later join cannot read the slot's previous occupant.
                if reg == abi.get_heap_base_register()
                    && width_bits == 64
                    && mem.get_size_bytes() == 8
                    && let Some(AbstractVal::Ref(ty)) = state.get(&slot)
                {
                    return Some(JirStmt::Assign {
                        dst: pool.get_or_alloc(slot, ty),
                        expr: JirExpr::ConstNull,
                    });
                }
                let loc = MachineLoc::Reg(reg);
                let av = state.get(&loc).cloned().unwrap_or(if width_bits <= 32 {
                    AbstractVal::Int
                } else {
                    AbstractVal::Long
                });
                let ty = av.to_java_type();
                state.insert(slot, av);
                let ty = ty?;
                let expr = Self::read_loc_with_type(loc, &ty, state, pool);
                (ty, expr)
            }
            Operand::Imm(imm) if mem.get_size_bytes() == 8 => {
                state.insert(slot, AbstractVal::Long);
                (JavaType::Long, JirExpr::ConstLong(imm))
            }
            Operand::Imm(imm) => {
                state.insert(slot, AbstractVal::Int);
                (JavaType::Int, JirExpr::ConstInt(imm as i32))
            }
            _ => return None,
        };
        Some(JirStmt::Assign {
            dst: pool.get_or_alloc(slot, &ty),
            expr,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_mem_store(
        m: &MemOperand,
        src_op: Operand,
        owner_internal: &str,
        state: &mut AbstractState,
        meta: &SvmMetadata,
        jdk: &JdkSymbols,
        abi: &dyn TargetAbi,
        pool: &mut LocalPool,
        fields: &mut MethodFields<'_>,
        stmts: &mut Vec<JirStmt>,
        needs_jdk_bridge: &mut bool,
    ) {
        if m.get_base() == Some(abi.get_stack_pointer_register()) && m.get_index().is_none() {
            if let Some(store) = Self::lift_stack_store(m, src_op, state, abi, pool) {
                stmts.push(store);
            }
            return;
        }

        let heap_reg = abi.get_heap_base_register();
        let (obj_reg, idx_reg, disp) = if m.get_base() == Some(heap_reg) && m.get_scale() == 8 {
            (m.get_index(), None, m.get_displacement())
        } else {
            (m.get_base(), m.get_index(), m.get_displacement())
        };
        let Some(base_reg) = obj_reg else {
            return;
        };
        let base_av = state
            .get(&MachineLoc::Reg(base_reg))
            .cloned()
            .unwrap_or(AbstractVal::Uninit);

        match base_av {
            AbstractVal::ClassInitInfo => {}
            AbstractVal::StaticPrimBase(heap_arr_off) => {
                let is_long = m.get_size_bytes() == 8;
                let ty = if is_long {
                    JavaType::Long
                } else {
                    JavaType::Int
                };
                let host = meta
                    .get_main_class()
                    .map(sanitize_internal_name)
                    .unwrap_or_else(|| owner_internal.to_string());
                let (name, desc) = fields.register_static_prim(
                    &host,
                    heap_arr_off,
                    disp as usize,
                    ty.clone(),
                    meta,
                );
                let val = Self::read_store_value(
                    src_op,
                    &ty,
                    &host,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::StoreStatic {
                    owner: host,
                    name,
                    desc,
                    value: val,
                });
            }
            AbstractVal::StaticObjBase(heap_arr_off) => {
                let StaticObjectInfo {
                    initial, stream, ..
                } = Self::static_object_info(
                    heap_arr_off,
                    m,
                    idx_reg.is_none(),
                    meta,
                    fields.skeleton,
                );
                let ty = stream.map_or_else(
                    || JavaType::Object("java/lang/Object".into()),
                    SystemStream::java_type,
                );
                let host = meta
                    .get_main_class()
                    .map(sanitize_internal_name)
                    .unwrap_or_else(|| owner_internal.to_string());
                let val = Self::read_store_value(
                    src_op,
                    &ty,
                    &host,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                if let Some(stream) = stream
                    && let Some(setter) = stream.setter(jdk)
                {
                    stmts.push(JirStmt::Invoke {
                        dst: None,
                        kind: setter.invoke_kind(),
                        owner: setter.get_owner().into(),
                        name: setter.get_name().into(),
                        desc: setter.get_descriptor().into(),
                        args: vec![val],
                        return_type: JavaType::Void,
                    });
                    return;
                }
                let (name, desc) = fields.register_static_obj(&host, initial, disp as usize, meta);
                stmts.push(JirStmt::StoreStatic {
                    owner: host,
                    name,
                    desc,
                    value: val,
                });
            }
            AbstractVal::ArrayListItrProxy => {
                if disp == 4 {
                    let list_ty = JavaType::Object("java/util/ArrayList".to_string());
                    let it_ty = JavaType::Object("java/util/Iterator".to_string());
                    let list_val = Self::read_store_value(
                        src_op,
                        &list_ty,
                        owner_internal,
                        state,
                        meta,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let base_loc = MachineLoc::Reg(base_reg);
                    let dst = pool.get_or_alloc(base_loc, &it_ty);
                    stmts.push(JirStmt::Invoke {
                        dst: Some(dst),
                        kind: InvokeKind::Virtual,
                        owner: "java/util/ArrayList".to_string(),
                        name: "iterator".to_string(),
                        desc: "()Ljava/util/Iterator;".to_string(),
                        args: vec![list_val],
                        return_type: it_ty.clone(),
                    });
                    let aliases: Vec<MachineLoc> = state
                        .collect_matching_locs(|av| *av == AbstractVal::ArrayListItrProxy)
                        .into_iter()
                        .filter(|loc| *loc != base_loc)
                        .collect();
                    for loc in aliases {
                        let alias_id = pool.get_or_alloc(loc, &it_ty);
                        stmts.push(JirStmt::Assign {
                            dst: alias_id,
                            expr: JirExpr::Local(dst, it_ty.clone()),
                        });
                    }
                }
            }
            AbstractVal::ItrHasNextView => {}
            AbstractVal::ArrayListElementsView => {
                *needs_jdk_bridge = true;
                let list_ty = JavaType::Object("java/util/ArrayList".to_string());
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                let list_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &list_ty, state, pool);
                let idx_expr = match idx_reg {
                    Some(ir) => Self::read_loc_as_int(MachineLoc::Reg(ir), state, pool),
                    None => JirExpr::ConstInt(((disp - 8) / 4).max(0) as i32),
                };
                let host = meta
                    .get_main_class()
                    .map(sanitize_internal_name)
                    .unwrap_or_else(|| owner_internal.to_string());
                let val = Self::read_store_value(
                    src_op,
                    &obj_ty,
                    &host,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Static,
                    owner: "__g2b_rt/SvmJdkBridge".to_string(),
                    name: "arrayListPut".to_string(),
                    desc: "(Ljava/util/ArrayList;ILjava/lang/Object;)V".to_string(),
                    args: vec![list_expr, idx_expr, val],
                    return_type: JavaType::Void,
                });
            }
            AbstractVal::Ref(JavaType::Array(elem)) => {
                let arr_ty = JavaType::Array(elem.clone());
                let arr_expr =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &arr_ty, state, pool);
                let elem_scale = match *elem {
                    JavaType::Boolean | JavaType::Byte => 1i64,
                    JavaType::Char | JavaType::Short => 2i64,
                    JavaType::Long | JavaType::Double => 8i64,
                    _ => 4i64,
                };
                let host = meta
                    .get_main_class()
                    .map(sanitize_internal_name)
                    .unwrap_or_else(|| owner_internal.to_string());
                let store_bytes = m.get_size_bytes() as i64;
                if idx_reg.is_none()
                    && disp >= 8
                    && store_bytes > elem_scale
                    && matches!(
                        *elem,
                        JavaType::Boolean
                            | JavaType::Byte
                            | JavaType::Char
                            | JavaType::Short
                            | JavaType::Int
                    )
                {
                    let count = (store_bytes / elem_scale) as usize;
                    let base_idx = ((disp - 8) / elem_scale) as i32;
                    let elem_bits = (elem_scale * 8) as i32;
                    let packed_ty = if store_bytes == 8 {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    };
                    let packed_val = Self::read_store_value(
                        src_op,
                        &packed_ty,
                        &host,
                        state,
                        meta,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    for k in 0..count {
                        let shift = (k as i32) * elem_bits;
                        let part = if store_bytes == 8 {
                            let shifted = if shift == 0 {
                                packed_val.clone()
                            } else {
                                JirExpr::Binary {
                                    op: BinaryOp::UShr,
                                    lhs: Box::new(packed_val.clone()),
                                    rhs: Box::new(JirExpr::ConstInt(shift)),
                                    java_type: JavaType::Long,
                                }
                            };
                            JirExpr::Unary {
                                op: UnaryOp::L2I,
                                operand: Box::new(shifted),
                                java_type: JavaType::Int,
                            }
                        } else if shift == 0 {
                            packed_val.clone()
                        } else {
                            JirExpr::Binary {
                                op: BinaryOp::UShr,
                                lhs: Box::new(packed_val.clone()),
                                rhs: Box::new(JirExpr::ConstInt(shift)),
                                java_type: JavaType::Int,
                            }
                        };
                        stmts.push(JirStmt::StoreArray {
                            array: arr_expr.clone(),
                            index: JirExpr::ConstInt(base_idx + k as i32),
                            elem_type: (*elem).clone(),
                            value: part,
                        });
                    }
                    return;
                }
                let idx_expr = match idx_reg {
                    Some(ir) => Self::read_loc_as_int(MachineLoc::Reg(ir), state, pool),
                    None => JirExpr::ConstInt(((disp - 8) / elem_scale) as i32),
                };
                let val = Self::read_store_value(
                    src_op,
                    &elem,
                    &host,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::StoreArray {
                    array: arr_expr,
                    index: idx_expr,
                    elem_type: *elem,
                    value: val,
                });
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) if cls == "java/util/ArrayList" => {
                if disp == 12 {
                    *needs_jdk_bridge = true;
                    let list_ty = JavaType::Object("java/util/ArrayList".to_string());
                    let list_expr =
                        Self::read_loc_with_type(MachineLoc::Reg(base_reg), &list_ty, state, pool);
                    let size_val = Self::read_store_value(
                        src_op,
                        &JavaType::Int,
                        owner_internal,
                        state,
                        meta,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    stmts.push(JirStmt::Invoke {
                        dst: None,
                        kind: InvokeKind::Static,
                        owner: "__g2b_rt/SvmJdkBridge".to_string(),
                        name: "arrayListSetSize".to_string(),
                        desc: "(Ljava/util/ArrayList;I)V".to_string(),
                        args: vec![list_expr, size_val],
                        return_type: JavaType::Void,
                    });
                }
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicLong" =>
            {
                let atom_ty =
                    JavaType::Object("java/util/concurrent/atomic/AtomicLong".to_string());
                let obj =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &atom_ty, state, pool);
                let val = Self::read_store_value(
                    src_op,
                    &JavaType::Long,
                    owner_internal,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: "java/util/concurrent/atomic/AtomicLong".to_string(),
                    name: "set".to_string(),
                    desc: "(J)V".to_string(),
                    args: vec![obj, val],
                    return_type: JavaType::Void,
                });
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicInteger" =>
            {
                let atom_ty =
                    JavaType::Object("java/util/concurrent/atomic/AtomicInteger".to_string());
                let obj =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &atom_ty, state, pool);
                let val = Self::read_store_value(
                    src_op,
                    &JavaType::Int,
                    owner_internal,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: "java/util/concurrent/atomic/AtomicInteger".to_string(),
                    name: "set".to_string(),
                    desc: "(I)V".to_string(),
                    args: vec![obj, val],
                    return_type: JavaType::Void,
                });
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicBoolean" =>
            {
                let atom_ty =
                    JavaType::Object("java/util/concurrent/atomic/AtomicBoolean".to_string());
                let obj =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &atom_ty, state, pool);
                let val = Self::read_store_value(
                    src_op,
                    &JavaType::Int,
                    owner_internal,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: "java/util/concurrent/atomic/AtomicBoolean".to_string(),
                    name: "set".to_string(),
                    desc: "(Z)V".to_string(),
                    args: vec![obj, val],
                    return_type: JavaType::Void,
                });
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
                if cls == "java/util/concurrent/atomic/AtomicReference" =>
            {
                let atom_ty =
                    JavaType::Object("java/util/concurrent/atomic/AtomicReference".to_string());
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                let obj =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &atom_ty, state, pool);
                let val = Self::read_store_value(
                    src_op,
                    &obj_ty,
                    owner_internal,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: "java/util/concurrent/atomic/AtomicReference".to_string(),
                    name: "set".to_string(),
                    desc: "(Ljava/lang/Object;)V".to_string(),
                    args: vec![obj, val],
                    return_type: JavaType::Void,
                });
            }
            AbstractVal::Ref(JavaType::Object(ref cls))
                if cls == "java/util/HashMap" || cls == "java/lang/Object" => {}
            AbstractVal::Ref(JavaType::Object(ref cls))
                if idx_reg.is_none()
                    && disp == 0xc0
                    && (cls.starts_with("java/") || cls.starts_with("javax/"))
                    && fields.skeleton.is_subtype(
                        &JavaType::Object(cls.clone()),
                        &JavaType::Object("java/awt/Container".to_string()),
                    ) =>
            {
                let cont_ty = JavaType::Object("java/awt/Container".to_string());
                let lm_ty = JavaType::Object("java/awt/LayoutManager".to_string());
                let recv =
                    Self::read_loc_with_type(MachineLoc::Reg(base_reg), &cont_ty, state, pool);
                let val = Self::read_store_value(
                    src_op,
                    &lm_ty,
                    owner_internal,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: "java/awt/Container".to_string(),
                    name: "setLayout".to_string(),
                    desc: "(Ljava/awt/LayoutManager;)V".to_string(),
                    args: vec![recv, val],
                    return_type: JavaType::Void,
                });
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) if cls == "java/lang/Integer" => {
                if disp == 4 {
                    let val = Self::read_store_value(
                        src_op,
                        &JavaType::Int,
                        owner_internal,
                        state,
                        meta,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let int_ty = JavaType::Object("java/lang/Integer".to_string());
                    let dst = pool.get_or_alloc(MachineLoc::Reg(base_reg), &int_ty);
                    stmts.push(JirStmt::Invoke {
                        dst: Some(dst),
                        kind: InvokeKind::Static,
                        owner: "java/lang/Integer".to_string(),
                        name: "valueOf".to_string(),
                        desc: "(I)Ljava/lang/Integer;".to_string(),
                        args: vec![val],
                        return_type: int_ty,
                    });
                }
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) if cls == "java/lang/Long" => {
                if disp == 8 {
                    let val = Self::read_store_value(
                        src_op,
                        &JavaType::Long,
                        owner_internal,
                        state,
                        meta,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let long_ty = JavaType::Object("java/lang/Long".to_string());
                    let dst = pool.get_or_alloc(MachineLoc::Reg(base_reg), &long_ty);
                    stmts.push(JirStmt::Invoke {
                        dst: Some(dst),
                        kind: InvokeKind::Static,
                        owner: "java/lang/Long".to_string(),
                        name: "valueOf".to_string(),
                        desc: "(J)Ljava/lang/Long;".to_string(),
                        args: vec![val],
                        return_type: long_ty,
                    });
                }
            }
            AbstractVal::Ref(JavaType::Object(ref cls)) => {
                let obj_expr = Self::read_loc_with_type(
                    MachineLoc::Reg(base_reg),
                    &JavaType::Object(cls.clone()),
                    state,
                    pool,
                );
                let off = disp as usize;
                let known_ref = fields.skeleton.is_known_reference_offset(cls, off);
                let src_is_ref = (m.get_size_bytes() == 4 && known_ref == Some(true))
                    || match src_op {
                        Operand::Reg { reg, .. } => state
                            .get(&MachineLoc::Reg(reg))
                            .is_some_and(|v| v.is_ref_like()),
                        Operand::Imm(imm) if m.get_size_bytes() == 4 && imm > 0x1000 => meta
                            .get_heap()
                            .decode_compressed_ref(imm as u32)
                            .is_some_and(|off| {
                                meta.get_heap().read_java_string(off).is_some()
                                    || meta
                                        .get_heap()
                                        .read_object_hub(off)
                                        .ok()
                                        .flatten()
                                        .and_then(|h| meta.find_hub_by_offset(h))
                                        .is_some()
                            }),
                        _ => false,
                    };
                if !src_is_ref && m.get_size_bytes() == 8 && disp % 8 == 4 {
                    let ref1 = fields.skeleton.is_known_reference_offset(cls, off) == Some(true);
                    let ref2 =
                        fields.skeleton.is_known_reference_offset(cls, off + 4) == Some(true);
                    let val64 = Self::read_store_value(
                        src_op,
                        &JavaType::Long,
                        owner_internal,
                        state,
                        meta,
                        pool,
                        fields,
                        needs_jdk_bridge,
                    );
                    let (t1, v1) = if ref1 {
                        let lo_val = if let Operand::Imm(imm) = src_op {
                            Self::read_store_value(
                                Operand::Imm((imm as u32) as i64),
                                &JavaType::Object("java/lang/Object".to_string()),
                                owner_internal,
                                state,
                                meta,
                                pool,
                                fields,
                                needs_jdk_bridge,
                            )
                        } else {
                            JirExpr::ConstNull
                        };
                        (JavaType::Object("java/lang/Object".to_string()), lo_val)
                    } else {
                        fields.record_prim_store(cls, off, 4, None);
                        (
                            JavaType::Int,
                            JirExpr::Unary {
                                op: UnaryOp::L2I,
                                operand: Box::new(val64.clone()),
                                java_type: JavaType::Int,
                            },
                        )
                    };
                    let (t2, v2) = if ref2 {
                        let hi_val = if let Operand::Imm(imm) = src_op {
                            Self::read_store_value(
                                Operand::Imm(((imm as u64) >> 32) as i64),
                                &JavaType::Object("java/lang/Object".to_string()),
                                owner_internal,
                                state,
                                meta,
                                pool,
                                fields,
                                needs_jdk_bridge,
                            )
                        } else {
                            JirExpr::ConstNull
                        };
                        (JavaType::Object("java/lang/Object".to_string()), hi_val)
                    } else {
                        fields.record_prim_store(cls, off + 4, 4, None);
                        (
                            JavaType::Int,
                            JirExpr::Unary {
                                op: UnaryOp::L2I,
                                operand: Box::new(JirExpr::Binary {
                                    op: BinaryOp::UShr,
                                    lhs: Box::new(val64),
                                    rhs: Box::new(JirExpr::ConstInt(32)),
                                    java_type: JavaType::Long,
                                }),
                                java_type: JavaType::Int,
                            },
                        )
                    };
                    let (n1, d1) = fields.register_instance_field(cls, off, t1);
                    let (n2, d2) = fields.register_instance_field(cls, off + 4, t2);
                    stmts.push(JirStmt::StoreField {
                        object: obj_expr.clone(),
                        owner: cls.clone(),
                        name: n1,
                        desc: d1,
                        value: v1,
                    });
                    stmts.push(JirStmt::StoreField {
                        object: obj_expr,
                        owner: cls.clone(),
                        name: n2,
                        desc: d2,
                        value: v2,
                    });
                    return;
                }
                let fty = if src_is_ref {
                    JavaType::Object("java/lang/Object".to_string())
                } else {
                    let imm_opt = match src_op {
                        Operand::Imm(imm) => Some(imm),
                        _ => None,
                    };
                    fields.record_prim_store(cls, off, m.get_size_bytes(), imm_opt);
                    if m.get_size_bytes() == 8 {
                        JavaType::Long
                    } else {
                        JavaType::Int
                    }
                };
                let (name, desc) = fields.register_instance_field(cls, off, fty.clone());
                let actual_ty = JavaType::from_descriptor(&desc);
                let val = Self::read_store_value(
                    src_op,
                    &actual_ty,
                    owner_internal,
                    state,
                    meta,
                    pool,
                    fields,
                    needs_jdk_bridge,
                );
                stmts.push(JirStmt::StoreField {
                    object: obj_expr,
                    owner: cls.clone(),
                    name,
                    desc,
                    value: val,
                });
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn read_store_value(
        src: Operand,
        ty: &JavaType,
        host_owner: &str,
        state: &AbstractState,
        meta: &SvmMetadata,
        pool: &mut LocalPool,
        fields: &mut MethodFields<'_>,
        needs_jdk_bridge: &mut bool,
    ) -> JirExpr {
        match src {
            Operand::Reg { reg, .. } => {
                Self::read_loc_with_type(MachineLoc::Reg(reg), ty, state, pool)
            }
            Operand::Imm(imm) => {
                if *ty == JavaType::Long {
                    JirExpr::ConstLong(imm)
                } else if ty.is_reference() {
                    if imm != 0
                        && let Some(obj_off) = meta.get_heap().decode_compressed_ref(imm as u32)
                    {
                        if let Some(stream) = fields.skeleton.system_stream_at(obj_off) {
                            return stream.load();
                        }
                        if let Some(s) = meta.get_heap().read_java_string(obj_off) {
                            return JirExpr::ConstString(s);
                        }
                        if let Some((e_owner, e_name, e_desc)) =
                            fields.skeleton.find_enum_constant_at(obj_off).cloned()
                        {
                            return JirExpr::LoadStatic {
                                owner: e_owner.clone(),
                                name: e_name,
                                desc: e_desc,
                                java_type: JavaType::Object(e_owner),
                            };
                        }
                        let (name, desc) = fields.register_hydrated_object(
                            host_owner,
                            obj_off,
                            ty.clone(),
                            meta,
                            needs_jdk_bridge,
                        );
                        return JirExpr::LoadStatic {
                            owner: host_owner.to_string(),
                            name,
                            desc,
                            java_type: ty.clone(),
                        };
                    }
                    JirExpr::ConstNull
                } else {
                    JirExpr::ConstInt(imm as i32)
                }
            }
            _ => JirExpr::ConstInt(0),
        }
    }

    fn build_lea_arithmetic(
        m: &MemOperand,
        is_long: bool,
        state: &AbstractState,
        pool: &mut LocalPool,
    ) -> JirExpr {
        let ty = if is_long {
            JavaType::Long
        } else {
            JavaType::Int
        };
        let mut acc: Option<JirExpr> = None;

        if let Some(base) = m.get_base() {
            acc = Some(Self::read_loc_numeric(
                MachineLoc::Reg(base),
                is_long,
                state,
                pool,
            ));
        }
        if let Some(index) = m.get_index() {
            let mut idx_expr = Self::read_loc_numeric(MachineLoc::Reg(index), is_long, state, pool);
            if m.get_scale() > 1 {
                let factor = if is_long {
                    JirExpr::ConstLong(m.get_scale() as i64)
                } else {
                    JirExpr::ConstInt(m.get_scale() as i32)
                };
                idx_expr = JirExpr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(idx_expr),
                    rhs: Box::new(factor),
                    java_type: ty.clone(),
                };
            }
            acc = Some(match acc {
                Some(a) => JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(a),
                    rhs: Box::new(idx_expr),
                    java_type: ty.clone(),
                },
                None => idx_expr,
            });
        }
        if m.get_displacement() != 0 {
            let disp_expr = if is_long {
                JirExpr::ConstLong(m.get_displacement())
            } else {
                JirExpr::ConstInt(m.get_displacement() as i32)
            };
            acc = Some(match acc {
                Some(a) => JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(a),
                    rhs: Box::new(disp_expr),
                    java_type: ty.clone(),
                },
                None => disp_expr,
            });
        }

        acc.unwrap_or({
            if is_long {
                JirExpr::ConstLong(0)
            } else {
                JirExpr::ConstInt(0)
            }
        })
    }

    fn read_operand_fp(
        image: &dyn BinaryImage,
        op: &Operand,
        is_double: bool,
        state: &AbstractState,
        pool: &mut LocalPool,
    ) -> JirExpr {
        match op {
            Operand::Reg { reg, .. } => {
                Self::read_loc_fp(MachineLoc::Reg(*reg), is_double, state, pool)
            }
            Operand::Mem(m) => {
                if m.get_base() == Some(RegId::Rip) {
                    let va = m.get_displacement() as u64;
                    if is_double {
                        if let Ok(b) = image.read_bytes_at_va(va, 8) {
                            let bits = u64::from_le_bytes([
                                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
                            ]);
                            return JirExpr::ConstDouble(f64::from_bits(bits));
                        }
                        return JirExpr::ConstDouble(0.0);
                    } else {
                        if let Ok(b) = image.read_bytes_at_va(va, 4) {
                            let bits = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
                            return JirExpr::ConstFloat(f32::from_bits(bits));
                        }
                        return JirExpr::ConstFloat(0.0);
                    }
                }
                if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() {
                    return Self::read_loc_fp(
                        MachineLoc::Stack(m.get_displacement()),
                        is_double,
                        state,
                        pool,
                    );
                }
                if is_double {
                    JirExpr::ConstDouble(0.0)
                } else {
                    JirExpr::ConstFloat(0.0)
                }
            }
            _ => {
                if is_double {
                    JirExpr::ConstDouble(0.0)
                } else {
                    JirExpr::ConstFloat(0.0)
                }
            }
        }
    }

    fn read_loc_fp(
        loc: MachineLoc,
        is_double: bool,
        state: &AbstractState,
        pool: &mut LocalPool,
    ) -> JirExpr {
        let ty = if is_double {
            JavaType::Double
        } else {
            JavaType::Float
        };
        let _ = state;
        let id = pool.get_or_alloc(loc, &ty);
        JirExpr::Local(id, ty)
    }

    #[allow(clippy::too_many_arguments)]
    fn read_operand_numeric(
        image: &dyn BinaryImage,
        op: &Operand,
        is_long: bool,
        owner_internal: &str,
        state: &AbstractState,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        pool: &mut LocalPool,
        fields: &mut MethodFields<'_>,
        needs_jdk_bridge: &mut bool,
    ) -> JirExpr {
        match op {
            Operand::Reg { reg, .. } => {
                Self::read_loc_numeric(MachineLoc::Reg(*reg), is_long, state, pool)
            }
            Operand::Imm(imm) => {
                if is_long {
                    JirExpr::ConstLong(*imm)
                } else {
                    JirExpr::ConstInt(*imm as i32)
                }
            }
            Operand::Mem(m) => {
                let empty_fields = HashMap::new();
                let expr = Self::lift_mem_load(
                    image,
                    m,
                    if is_long { 64 } else { 32 },
                    MemSignKind::Neutral,
                    owner_internal,
                    state,
                    &empty_fields,
                    meta,
                    abi,
                    pool,
                    fields,
                    needs_jdk_bridge,
                )
                .0
                .unwrap_or(JirExpr::ConstInt(0));
                if is_long && expr.get_type() != JavaType::Long {
                    JirExpr::Unary {
                        op: UnaryOp::I2L,
                        operand: Box::new(expr),
                        java_type: JavaType::Long,
                    }
                } else {
                    expr
                }
            }
            _ => {
                if is_long {
                    JirExpr::ConstLong(0)
                } else {
                    JirExpr::ConstInt(0)
                }
            }
        }
    }

    fn read_loc_numeric(
        loc: MachineLoc,
        is_long: bool,
        state: &AbstractState,
        pool: &mut LocalPool,
    ) -> JirExpr {
        let cur = state.get(&loc).cloned().unwrap_or(AbstractVal::Int);
        if is_long {
            match cur {
                AbstractVal::Long => {
                    let id = pool.get_or_alloc(loc, &JavaType::Long);
                    JirExpr::Local(id, JavaType::Long)
                }
                _ => {
                    let id = pool.get_or_alloc(loc, &JavaType::Int);
                    JirExpr::Unary {
                        op: UnaryOp::I2L,
                        operand: Box::new(JirExpr::Local(id, JavaType::Int)),
                        java_type: JavaType::Long,
                    }
                }
            }
        } else {
            match cur {
                AbstractVal::Long => {
                    let id = pool.get_or_alloc(loc, &JavaType::Long);
                    JirExpr::Unary {
                        op: UnaryOp::L2I,
                        operand: Box::new(JirExpr::Local(id, JavaType::Long)),
                        java_type: JavaType::Int,
                    }
                }
                _ => {
                    let id = pool.get_or_alloc(loc, &JavaType::Int);
                    JirExpr::Local(id, JavaType::Int)
                }
            }
        }
    }

    fn read_loc_as_int(loc: MachineLoc, state: &AbstractState, pool: &mut LocalPool) -> JirExpr {
        Self::read_loc_numeric(loc, false, state, pool)
    }

    fn read_loc_with_type(
        loc: MachineLoc,
        expected: &JavaType,
        state: &AbstractState,
        pool: &mut LocalPool,
    ) -> JirExpr {
        if let Some(av) = state.get(&loc) {
            match av {
                AbstractVal::HeapString(s) => return JirExpr::ConstString(s.clone()),
                AbstractVal::HeapClass(c) => return JirExpr::ConstClass(c.clone()),
                AbstractVal::Null if expected.is_reference() => return JirExpr::ConstNull,
                _ => {}
            }
        }
        if expected.is_int_like() {
            return Self::read_loc_numeric(loc, false, state, pool);
        }
        if *expected == JavaType::Long {
            return Self::read_loc_numeric(loc, true, state, pool);
        }
        if *expected == JavaType::Double {
            return Self::read_loc_fp(loc, true, state, pool);
        }
        if *expected == JavaType::Float {
            return Self::read_loc_fp(loc, false, state, pool);
        }
        let actual_ty = state
            .get(&loc)
            .and_then(|av| av.to_java_type())
            .unwrap_or_else(|| expected.clone());
        let id = pool.get_or_alloc(loc, &actual_ty);
        JirExpr::Local(id, LocalPool::canonicalize_type(&actual_ty))
    }

    fn read_operand_ref(op: &Operand, state: &AbstractState, pool: &mut LocalPool) -> JirExpr {
        match op {
            Operand::Reg { reg, .. } => {
                let obj_ty = JavaType::Object("java/lang/Object".to_string());
                Self::read_loc_with_type(MachineLoc::Reg(*reg), &obj_ty, state, pool)
            }
            _ => JirExpr::ConstNull,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn materialize_abstract(
        av: &AbstractVal,
        loc: MachineLoc,
        meta: &SvmMetadata,
        owner_internal: &str,
        pool: &mut LocalPool,
        fields: &mut MethodFields<'_>,
        needs_jdk_bridge: &mut bool,
    ) -> JirExpr {
        match av {
            AbstractVal::HeapString(s) => JirExpr::ConstString(s.clone()),
            AbstractVal::HeapClass(c) => JirExpr::ConstClass(c.clone()),
            AbstractVal::HeapHydrated(heap_off, ty) => {
                if let Some(stream) = fields.skeleton.system_stream_at(*heap_off) {
                    return stream.load();
                }
                if let Some((e_owner, e_name, e_desc)) =
                    fields.skeleton.find_enum_constant_at(*heap_off).cloned()
                {
                    return JirExpr::LoadStatic {
                        owner: e_owner.clone(),
                        name: e_name,
                        desc: e_desc,
                        java_type: JavaType::Object(e_owner),
                    };
                }
                if let JavaType::Object(cls) = ty
                    && (cls.starts_with("jdk/internal/")
                        || cls.starts_with("sun/")
                        || cls.starts_with("com/oracle/svm/")
                        || cls.starts_with("com/oracle/graal/"))
                {
                    return JirExpr::ConstNull;
                }
                let host = meta
                    .get_main_class()
                    .map(sanitize_internal_name)
                    .unwrap_or_else(|| owner_internal.to_string());
                let (name, desc) = fields.register_hydrated_object(
                    &host,
                    *heap_off,
                    ty.clone(),
                    meta,
                    needs_jdk_bridge,
                );
                JirExpr::LoadStatic {
                    owner: host,
                    name,
                    desc,
                    java_type: ty.clone(),
                }
            }
            AbstractVal::Null => JirExpr::ConstNull,
            _ => {
                let ty = av
                    .to_java_type()
                    .unwrap_or(JavaType::Object("java/lang/Object".to_string()));
                let id = pool.get_or_alloc(loc, &ty);
                JirExpr::Local(id, LocalPool::canonicalize_type(&ty))
            }
        }
    }

    fn emit_edge_coercions(
        cur_state: &AbstractState,
        succ_in: &AbstractState,
        skeleton: &FieldSkeleton,
        pool: &mut LocalPool,
        stmts: &mut Vec<JirStmt>,
    ) {
        let keys = succ_in.sorted_keys();
        for loc in keys {
            let Some(succ_av) = succ_in.get(&loc) else {
                continue;
            };
            let Some(succ_ty) = succ_av.to_java_type() else {
                continue;
            };
            let succ_canon = LocalPool::canonicalize_type(&succ_ty);
            let Some(cur_av) = cur_state.get(&loc) else {
                continue;
            };
            if matches!(cur_av, AbstractVal::Null) && succ_canon.is_reference() {
                let dst_id = pool.get_or_alloc(loc, &succ_canon);
                stmts.push(JirStmt::Assign {
                    dst: dst_id,
                    expr: JirExpr::ConstNull,
                });
                continue;
            }
            let Some(cur_ty) = cur_av.to_java_type() else {
                continue;
            };
            let cur_canon = LocalPool::canonicalize_type(&cur_ty);
            if cur_canon == succ_canon {
                continue;
            }
            if cur_canon.is_reference()
                && succ_canon.is_reference()
                && (cur_canon == JavaType::Null
                    || matches!(
                        &succ_canon,
                        JavaType::Object(c)
                            if c == "java/lang/Object" || c == "java/lang/Throwable"
                    )
                    || skeleton.is_subtype(&cur_canon, &succ_canon))
            {
                let src_id = pool.get_or_alloc(loc, &cur_canon);
                let dst_id = pool.get_or_alloc(loc, &succ_canon);
                if src_id != dst_id {
                    stmts.push(JirStmt::Assign {
                        dst: dst_id,
                        expr: JirExpr::Local(src_id, cur_canon),
                    });
                }
            } else if cur_canon == JavaType::Int && succ_canon == JavaType::Long {
                let src_id = pool.get_or_alloc(loc, &JavaType::Int);
                let dst_id = pool.get_or_alloc(loc, &JavaType::Long);
                stmts.push(JirStmt::Assign {
                    dst: dst_id,
                    expr: JirExpr::Unary {
                        op: UnaryOp::I2L,
                        operand: Box::new(JirExpr::Local(src_id, JavaType::Int)),
                        java_type: JavaType::Long,
                    },
                });
            }
        }
    }

    fn operand_is_ref(op: &Operand, state: &AbstractState) -> bool {
        match op {
            Operand::Reg { reg, .. } => state
                .get(&MachineLoc::Reg(*reg))
                .is_some_and(|v| v.is_ref_like()),
            _ => false,
        }
    }

    fn operand_is_64_int(op: &Operand, state: &AbstractState) -> bool {
        match op {
            Operand::Reg { reg, width_bits } => {
                *width_bits == 64
                    && matches!(state.get(&MachineLoc::Reg(*reg)), Some(AbstractVal::Long))
            }
            _ => false,
        }
    }

    fn is_ignored_svm_instruction(ins: &DecodedInstruction, abi: &dyn TargetAbi) -> bool {
        let sp = abi.get_stack_pointer_register();
        let thread = abi.get_thread_register();
        if ins.get_op() == OpKind::Nop {
            return true;
        }
        if ins.get_op() == OpKind::Lea
            && let [Operand::Reg { .. }, Operand::Mem(m)] = ins.get_operands()
            && m.get_base() == Some(sp)
        {
            return true;
        }
        if matches!(ins.get_op(), OpKind::Add | OpKind::Sub | OpKind::Mov)
            && let Some(Operand::Reg { reg, .. }) = ins.get_operands().first()
            && *reg == sp
        {
            return true;
        }
        if ins.get_op() == OpKind::Cmp
            && ins
                .get_operands()
                .iter()
                .any(|op| matches!(op, Operand::Mem(m) if m.get_base() == Some(thread)))
        {
            return true;
        }
        false
    }

    fn map_cc(cc: ConditionCode, is_ref_cmp: bool) -> JirCmp {
        if is_ref_cmp {
            return match cc {
                ConditionCode::Eq => JirCmp::Eq,
                _ => JirCmp::Ne,
            };
        }
        match cc {
            ConditionCode::Eq => JirCmp::Eq,
            ConditionCode::Ne => JirCmp::Ne,
            ConditionCode::Lt | ConditionCode::Sign => JirCmp::Lt,
            ConditionCode::Le => JirCmp::Le,
            ConditionCode::Gt => JirCmp::Gt,
            ConditionCode::Ge | ConditionCode::NoSign => JirCmp::Ge,
            ConditionCode::Below => JirCmp::UnsignedLt,
            ConditionCode::BelowEq => JirCmp::UnsignedLe,
            ConditionCode::Above => JirCmp::UnsignedGt,
            ConditionCode::AboveEq => JirCmp::UnsignedGe,
            _ => JirCmp::Ne,
        }
    }

    fn java_type_to_abstract(ty: &JavaType) -> AbstractVal {
        match ty {
            JavaType::Long => AbstractVal::Long,
            JavaType::Float => AbstractVal::Float,
            JavaType::Double => AbstractVal::Double,
            JavaType::Null => AbstractVal::Null,
            t if t.is_reference() => AbstractVal::Ref(t.clone()),
            _ => AbstractVal::Int,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_null_spill_clears_the_typed_local_without_retyping_primitive_slots() {
        let abi = g2b_arch::SvmWin64Abi;
        let mut pool = LocalPool::new();
        let mut state = AbstractState::new();
        let ty = JavaType::Object("test/Resource".into());
        let slot = MachineLoc::Stack(24);
        let id = pool.get_or_alloc(slot, &ty);
        state.insert(slot, AbstractVal::Ref(ty.clone()));
        let store = |off, size, state: &mut AbstractState, pool: &mut LocalPool| {
            let mem = MemOperand::new(Some(abi.get_stack_pointer_register()), None, 1, off, size);
            let src = Operand::Reg {
                reg: abi.get_heap_base_register(),
                width_bits: u16::from(size) * 8,
            };
            MethodLifter::lift_stack_store(&mem, src, state, &abi, pool).unwrap()
        };
        assert_eq!(
            store(24, 8, &mut state, &mut pool),
            JirStmt::Assign {
                dst: id,
                expr: JirExpr::ConstNull,
            }
        );
        assert_eq!(state.get(&slot), Some(&AbstractVal::Ref(ty)));
        state.insert(MachineLoc::Stack(32), AbstractVal::Long);
        for (off, size) in [(32, 8), (24, 4)] {
            assert!(!matches!(
                store(off, size, &mut state, &mut pool),
                JirStmt::Assign {
                    expr: JirExpr::ConstNull,
                    ..
                }
            ));
        }
    }

    #[test]
    fn joined_string_never_reuses_the_literal_or_an_incompatible_layout() {
        let skeleton = FieldSkeleton::default();
        let literal = AbstractVal::HeapString("fallback".into());
        let erased = JavaType::Object("java/lang/Object".into());
        let string = JavaType::Object("java/lang/String".into());
        let other = AbstractVal::Ref(JavaType::Object("java/io/PrintStream".into()));
        let joined = literal.join(&AbstractVal::Ref(erased.clone()), &skeleton);
        assert_eq!(joined.to_java_type(), Some(erased.clone()));
        assert!(joined.has_string_layout());
        assert_eq!(joined.join(&literal, &skeleton), joined);
        assert_eq!(
            AbstractVal::Null.join(&literal, &skeleton),
            AbstractVal::Ref(string)
        );
        let mixed = joined.join(&other, &skeleton);
        assert_eq!(mixed.to_java_type(), Some(erased));
        assert!(!mixed.has_string_layout());
        assert_eq!(literal.join(&mixed, &skeleton), mixed);
    }

    #[test]
    fn merging_method_fields_widens_conflicts_and_preserves_first_resource() {
        let key = ("Example".to_string(), 8);
        let mut fields = DiscoveredFields::default();
        let mut seen = HashSet::new();
        for (name, ty, byte) in [
            ("first", JavaType::Int, 1),
            ("second", JavaType::Object("Example".into()), 2),
        ] {
            let mut delta = DiscoveredFields::default();
            delta.instance_fields.insert(
                key.clone(),
                FieldSpec::new(name.into(), ty, false, 0x0001, key.1, None),
            );
            delta.prim_evidence.insert(
                key.clone(),
                FieldPrimEvidence {
                    seen_int32: byte == 1,
                    seen_float32: byte == 2,
                    ..Default::default()
                },
            );
            delta
                .blobs
                .push(EmbeddedResource::new("data.bin".into(), vec![byte]));
            fields.merge(delta, &mut seen);
        }
        let field = &fields.instance_fields[&key];
        assert_eq!(field.get_name(), "first");
        assert_eq!(
            field.get_java_type(),
            &JavaType::Object("java/lang/Object".into())
        );
        let evidence = &fields.prim_evidence[&key];
        assert!(evidence.seen_int32 && evidence.seen_float32);
        assert_eq!(fields.blobs.len(), 1);
        assert_eq!(fields.blobs[0].get_bytes(), &[1]);
    }
}
