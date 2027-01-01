mod slots;

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use g2b_ir::types::sanitize_internal_name;
use g2b_ir::{
    BinaryOp, FieldSpec, InvokeKind, JavaType, JirClass, JirCmp, JirExpr, JirLocal, JirMethod,
    JirStmt, JirTerminator, LambdaDesugarInfo, MethodOutliner, StaticInitValue, UnaryOp,
};
use g2b_svm::HeapGraphValue;

use crate::bridge::BRIDGE_CLASS_NAME;
use crate::{ConstantPool, JvmError, JvmResult};

pub type ClassFieldMap = HashMap<String, HashMap<usize, (String, JavaType)>>;
pub type ClassSuperMap = HashMap<String, (Option<String>, Vec<String>)>;

#[derive(Debug, Clone)]
pub struct EmittedClass {
    internal_name: String,
    bytes: Vec<u8>,
}

impl EmittedClass {
    pub fn new(internal_name: String, bytes: Vec<u8>) -> Self {
        Self {
            internal_name,
            bytes,
        }
    }

    pub fn get_internal_name(&self) -> &str {
        &self.internal_name
    }

    pub fn get_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

#[derive(Debug, Clone)]
struct BootstrapMethodSpec {
    bsm_ref: u16,
    args: Vec<u16>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum VerificationType {
    Top,
    Integer,
    Float,
    Double,
    Long,
    Object(u16),
}

impl VerificationType {
    fn from_java_type(ty: &JavaType, cp: &mut ConstantPool) -> Self {
        match ty {
            JavaType::Long => VerificationType::Long,
            JavaType::Float => VerificationType::Float,
            JavaType::Double => VerificationType::Double,
            JavaType::Object(cls) => VerificationType::Object(cp.add_class(cls)),
            JavaType::Array(_) => VerificationType::Object(cp.add_class(&ty.get_descriptor())),
            JavaType::Null | JavaType::Unknown => {
                VerificationType::Object(cp.add_class("java/lang/Object"))
            }
            _ => VerificationType::Integer,
        }
    }

    fn write_to(&self, out: &mut Vec<u8>) {
        match self {
            VerificationType::Top => out.push(0),
            VerificationType::Integer => out.push(1),
            VerificationType::Float => out.push(2),
            VerificationType::Double => out.push(3),
            VerificationType::Long => out.push(4),
            VerificationType::Object(idx) => {
                out.push(7);
                out.extend_from_slice(&idx.to_be_bytes());
            }
        }
    }
}

struct BranchPatch {
    opcode_pc: usize,
    slot_offset: usize,
    target_label: u32,
    wide: bool,
}

struct CodeWriter {
    code: Vec<u8>,
    labels: HashMap<u32, usize>,
    patches: Vec<BranchPatch>,
    next_synth_label: u32,
    cur_stack: i32,
    max_stack: u16,
    wide_branches: bool,
    cur_frame_locals: Vec<VerificationType>,
    synth_label_locals: HashMap<usize, Vec<VerificationType>>,
}

impl CodeWriter {
    fn new(first_synth_label: u32) -> Self {
        Self {
            code: Vec::new(),
            labels: HashMap::new(),
            patches: Vec::new(),
            next_synth_label: first_synth_label,
            cur_stack: 0,
            max_stack: 0,
            wide_branches: false,
            cur_frame_locals: Vec::new(),
            synth_label_locals: HashMap::new(),
        }
    }

    fn with_wide_branches(mut self, wide: bool) -> Self {
        self.wide_branches = wide;
        self
    }

    fn alloc_label(&mut self) -> u32 {
        let l = self.next_synth_label;
        self.next_synth_label += 1;
        l
    }

    fn bind_label(&mut self, label: u32) {
        self.labels.insert(label, self.code.len());
    }

    fn bind_synth_label(&mut self, label: u32) {
        let pc = self.code.len();
        self.labels.insert(label, pc);
        self.synth_label_locals
            .insert(pc, self.cur_frame_locals.clone());
    }

    fn adjust_stack(&mut self, delta: i32) {
        self.cur_stack += delta;
        if self.cur_stack < 0 {
            self.cur_stack = 0;
        }
        if self.cur_stack as u16 > self.max_stack {
            self.max_stack = self.cur_stack as u16;
        }
    }

    fn emit_u8(&mut self, op: u8, stack_delta: i32) {
        self.code.push(op);
        self.adjust_stack(stack_delta);
    }

    fn emit_u8_u8(&mut self, op: u8, arg: u8, stack_delta: i32) {
        self.code.push(op);
        self.code.push(arg);
        self.adjust_stack(stack_delta);
    }

    fn emit_u8_u16(&mut self, op: u8, arg: u16, stack_delta: i32) {
        self.code.push(op);
        self.code.extend_from_slice(&arg.to_be_bytes());
        self.adjust_stack(stack_delta);
    }

    fn emit_branch(&mut self, op: u8, target_label: u32, stack_delta: i32) {
        if !self.wide_branches {
            let opcode_pc = self.code.len();
            self.code.push(op);
            let slot_offset = self.code.len();
            self.code.extend_from_slice(&0i16.to_be_bytes());
            self.adjust_stack(stack_delta);
            self.patches.push(BranchPatch {
                opcode_pc,
                slot_offset,
                target_label,
                wide: false,
            });
            return;
        }
        if op == 0xa7 {
            let opcode_pc = self.code.len();
            self.code.push(0xc8);
            let slot_offset = self.code.len();
            self.code.extend_from_slice(&0i32.to_be_bytes());
            self.patches.push(BranchPatch {
                opcode_pc,
                slot_offset,
                target_label,
                wide: true,
            });
            return;
        }
        let inv_op = match op {
            0x99..=0xa6 => {
                if op % 2 == 1 {
                    op + 1
                } else {
                    op - 1
                }
            }
            0xc6 => 0xc7,
            0xc7 => 0xc6,
            _ => op,
        };
        let skip_lbl = self.alloc_label();
        let cond_pc = self.code.len();
        self.code.push(inv_op);
        let cond_slot = self.code.len();
        self.code.extend_from_slice(&0i16.to_be_bytes());
        self.adjust_stack(stack_delta);
        self.patches.push(BranchPatch {
            opcode_pc: cond_pc,
            slot_offset: cond_slot,
            target_label: skip_lbl,
            wide: false,
        });
        let goto_pc = self.code.len();
        self.code.push(0xc8);
        let goto_slot = self.code.len();
        self.code.extend_from_slice(&0i32.to_be_bytes());
        self.patches.push(BranchPatch {
            opcode_pc: goto_pc,
            slot_offset: goto_slot,
            target_label,
            wide: true,
        });
        self.bind_synth_label(skip_lbl);
    }

    fn emit_tableswitch(&mut self, low: i32, high: i32, targets: &[u32], default_label: u32) {
        let opcode_pc = self.code.len();
        self.code.push(0xaa);
        self.adjust_stack(-1);
        while !self.code.len().is_multiple_of(4) {
            self.code.push(0);
        }
        let def_slot = self.code.len();
        self.code.extend_from_slice(&0i32.to_be_bytes());
        self.patches.push(BranchPatch {
            opcode_pc,
            slot_offset: def_slot,
            target_label: default_label,
            wide: true,
        });
        self.code.extend_from_slice(&low.to_be_bytes());
        self.code.extend_from_slice(&high.to_be_bytes());
        for &target_label in targets {
            let slot_offset = self.code.len();
            self.code.extend_from_slice(&0i32.to_be_bytes());
            self.patches.push(BranchPatch {
                opcode_pc,
                slot_offset,
                target_label,
                wide: true,
            });
        }
    }

    fn emit_lookupswitch(&mut self, cases: &[(i32, u32)], default_label: u32) {
        let opcode_pc = self.code.len();
        self.code.push(0xab);
        self.adjust_stack(-1);
        while !self.code.len().is_multiple_of(4) {
            self.code.push(0);
        }
        let def_slot = self.code.len();
        self.code.extend_from_slice(&0i32.to_be_bytes());
        self.patches.push(BranchPatch {
            opcode_pc,
            slot_offset: def_slot,
            target_label: default_label,
            wide: true,
        });
        self.code
            .extend_from_slice(&(cases.len() as i32).to_be_bytes());
        for &(key, target_label) in cases {
            self.code.extend_from_slice(&key.to_be_bytes());
            let slot_offset = self.code.len();
            self.code.extend_from_slice(&0i32.to_be_bytes());
            self.patches.push(BranchPatch {
                opcode_pc,
                slot_offset,
                target_label,
                wide: true,
            });
        }
    }

    fn emit_goto(&mut self, target_label: u32) {
        self.emit_branch(0xa7, target_label, 0);
    }

    fn emit_push_int(&mut self, value: i32, cp: &mut ConstantPool) {
        match value {
            -1 => self.emit_u8(0x02, 1),
            0 => self.emit_u8(0x03, 1),
            1 => self.emit_u8(0x04, 1),
            2 => self.emit_u8(0x05, 1),
            3 => self.emit_u8(0x06, 1),
            4 => self.emit_u8(0x07, 1),
            5 => self.emit_u8(0x08, 1),
            -128..=127 => self.emit_u8_u8(0x10, value as i8 as u8, 1),
            -32768..=32767 => self.emit_u8_u16(0x11, value as i16 as u16, 1),
            _ => {
                let idx = cp.add_integer(value);
                self.emit_ldc(idx, 1);
            }
        }
    }

    fn emit_push_long(&mut self, value: i64, cp: &mut ConstantPool) {
        match value {
            0 => self.emit_u8(0x09, 2),
            1 => self.emit_u8(0x0a, 2),
            _ => {
                let idx = cp.add_long(value);
                self.emit_u8_u16(0x14, idx, 2);
            }
        }
    }

    fn emit_push_float(&mut self, value: f32, cp: &mut ConstantPool) {
        match value.to_bits() {
            0x0000_0000 => self.emit_u8(0x0b, 1),
            0x3f80_0000 => self.emit_u8(0x0c, 1),
            0x4000_0000 => self.emit_u8(0x0d, 1),
            _ => {
                let idx = cp.add_float(value);
                self.emit_ldc(idx, 1);
            }
        }
    }

    fn emit_push_double(&mut self, value: f64, cp: &mut ConstantPool) {
        match value.to_bits() {
            0x0000_0000_0000_0000 => self.emit_u8(0x0e, 2),
            0x3ff0_0000_0000_0000 => self.emit_u8(0x0f, 2),
            _ => {
                let idx = cp.add_double(value);
                self.emit_u8_u16(0x14, idx, 2);
            }
        }
    }

    fn emit_ldc(&mut self, idx: u16, stack_delta: i32) {
        if idx <= 255 {
            self.emit_u8_u8(0x12, idx as u8, stack_delta);
        } else {
            self.emit_u8_u16(0x13, idx, stack_delta);
        }
    }

    fn emit_load_local(&mut self, slot: u16, ty: &JavaType) {
        if *ty == JavaType::Long {
            match slot {
                0..=3 => self.emit_u8(0x1e + slot as u8, 2),
                4..=255 => self.emit_u8_u8(0x16, slot as u8, 2),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x16, slot, 2);
                }
            }
        } else if *ty == JavaType::Float {
            match slot {
                0..=3 => self.emit_u8(0x22 + slot as u8, 1),
                4..=255 => self.emit_u8_u8(0x17, slot as u8, 1),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x17, slot, 1);
                }
            }
        } else if *ty == JavaType::Double {
            match slot {
                0..=3 => self.emit_u8(0x26 + slot as u8, 2),
                4..=255 => self.emit_u8_u8(0x18, slot as u8, 2),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x18, slot, 2);
                }
            }
        } else if ty.is_reference() {
            match slot {
                0..=3 => self.emit_u8(0x2a + slot as u8, 1),
                4..=255 => self.emit_u8_u8(0x19, slot as u8, 1),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x19, slot, 1);
                }
            }
        } else {
            match slot {
                0..=3 => self.emit_u8(0x1a + slot as u8, 1),
                4..=255 => self.emit_u8_u8(0x15, slot as u8, 1),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x15, slot, 1);
                }
            }
        }
    }

    fn emit_store_local(&mut self, slot: u16, ty: &JavaType) {
        if *ty == JavaType::Long {
            match slot {
                0..=3 => self.emit_u8(0x3f + slot as u8, -2),
                4..=255 => self.emit_u8_u8(0x37, slot as u8, -2),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x37, slot, -2);
                }
            }
        } else if *ty == JavaType::Float {
            match slot {
                0..=3 => self.emit_u8(0x43 + slot as u8, -1),
                4..=255 => self.emit_u8_u8(0x38, slot as u8, -1),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x38, slot, -1);
                }
            }
        } else if *ty == JavaType::Double {
            match slot {
                0..=3 => self.emit_u8(0x47 + slot as u8, -2),
                4..=255 => self.emit_u8_u8(0x39, slot as u8, -2),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x39, slot, -2);
                }
            }
        } else if ty.is_reference() {
            match slot {
                0..=3 => self.emit_u8(0x4b + slot as u8, -1),
                4..=255 => self.emit_u8_u8(0x3a, slot as u8, -1),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x3a, slot, -1);
                }
            }
        } else {
            match slot {
                0..=3 => self.emit_u8(0x3b + slot as u8, -1),
                4..=255 => self.emit_u8_u8(0x36, slot as u8, -1),
                _ => {
                    self.code.push(0xc4);
                    self.emit_u8_u16(0x36, slot, -1);
                }
            }
        }
    }

    fn patch_all(&mut self) -> JvmResult<BTreeMap<usize, Option<u16>>> {
        let mut target_pcs = BTreeMap::new();
        for patch in &self.patches {
            let Some(&target_pc) = self.labels.get(&patch.target_label) else {
                return Err(JvmError::Emit(format!(
                    "unbound branch target label {}",
                    patch.target_label
                )));
            };
            target_pcs.insert(target_pc, None);
            let delta = target_pc as isize - patch.opcode_pc as isize;
            if patch.wide {
                let d32 = i32::try_from(delta)
                    .map_err(|_| JvmError::Emit("branch offset exceeds i32".into()))?;
                self.code[patch.slot_offset..patch.slot_offset + 4]
                    .copy_from_slice(&d32.to_be_bytes());
            } else {
                let d16 = i16::try_from(delta)
                    .map_err(|_| JvmError::Emit(format!("branch offset {delta} exceeds i16")))?;
                self.code[patch.slot_offset..patch.slot_offset + 2]
                    .copy_from_slice(&d16.to_be_bytes());
            }
        }
        Ok(target_pcs)
    }
}

pub struct ClassEmitter;

#[cfg(test)]
mod exception_tests;

impl ClassEmitter {
    pub fn emit_class(class: &JirClass, major_version: u16) -> JvmResult<EmittedClass> {
        let empty_fields = HashMap::new();
        let empty_supers = HashMap::new();
        Self::emit_class_with_context(class, major_version, &empty_fields, &empty_supers)
    }

    pub fn emit_class_with_field_map(
        class: &JirClass,
        major_version: u16,
        field_map: &ClassFieldMap,
    ) -> JvmResult<EmittedClass> {
        let empty_supers = HashMap::new();
        Self::emit_class_with_context(class, major_version, field_map, &empty_supers)
    }

    pub fn emit_class_with_context(
        class: &JirClass,
        major_version: u16,
        field_map: &ClassFieldMap,
        super_map: &ClassSuperMap,
    ) -> JvmResult<EmittedClass> {
        let mut cp = ConstantPool::new();
        let mut bootstrap_methods: Vec<BootstrapMethodSpec> = Vec::new();

        let this_idx = cp.add_class(class.get_internal_name());
        let super_idx = cp.add_class(class.get_super_name());
        let mut iface_indices = Vec::with_capacity(class.get_interfaces().len());
        for iface in class.get_interfaces() {
            iface_indices.push(cp.add_class(iface));
        }

        let is_interface = (class.get_access_flags() & 0x0200) != 0;
        let mut field_records = Vec::with_capacity(class.get_fields().len());
        for f in class.get_fields() {
            if is_interface && !f.is_static() {
                continue;
            }
            let flags = if is_interface {
                (f.get_access_flags() & !0x0006) | 0x0019
            } else {
                f.get_access_flags()
            };
            let name_idx = cp.add_utf8(f.get_name());
            let desc_idx = cp.add_utf8(&f.get_java_type().get_descriptor());
            field_records.push((flags, name_idx, desc_idx));
        }

        let code_attr_idx = cp.add_utf8("Code");
        let smt_attr_idx = cp.add_utf8("StackMapTable");

        let mut method_blobs: Vec<Vec<u8>> = Vec::new();

        if !is_interface && class.get_super_constructors().is_none() {
            method_blobs.push(Self::emit_default_init(
                class.get_super_name(),
                &mut cp,
                code_attr_idx,
            ));
        }

        let static_inits: Vec<&FieldSpec> = class
            .get_fields()
            .iter()
            .filter(|f| f.is_static() && f.get_init_value().is_some())
            .collect();
        let has_lifted_clinit = class
            .get_methods()
            .iter()
            .any(|m| m.get_name() == "<clinit>");
        let rename_lifted_clinit = !static_inits.is_empty() && has_lifted_clinit;
        if !static_inits.is_empty() {
            method_blobs.extend(Self::emit_clinit_chunked(
                class.get_internal_name(),
                is_interface,
                &static_inits,
                field_map,
                rename_lifted_clinit,
                &mut cp,
                code_attr_idx,
            ));
        }

        let mut seen_methods: HashSet<(String, String)> = HashSet::new();
        if !is_interface && class.get_super_constructors().is_none() {
            seen_methods.insert(("<init>".to_string(), "()V".to_string()));
        }
        if !static_inits.is_empty() {
            seen_methods.insert(("<clinit>".to_string(), "()V".to_string()));
        }
        let mut dup_counter = 0usize;
        let mut outline_counter = 0usize;

        for m in class.get_methods() {
            let is_lifted_ctor = m.get_name() == "<init>";
            let mut emit_name = if is_lifted_ctor {
                "__g2b_init".to_string()
            } else if rename_lifted_clinit && m.get_name() == "<clinit>" {
                "__g2b_lifted_clinit".to_string()
            } else {
                m.get_name().to_string()
            };
            let desc = m.get_signature().get_descriptor();
            if !seen_methods.insert((emit_name.clone(), desc.clone())) {
                if emit_name == "<clinit>" {
                    continue;
                }
                loop {
                    dup_counter += 1;
                    let candidate = format!("{emit_name}$g2b_{dup_counter}");
                    if seen_methods.insert((candidate.clone(), desc.clone())) {
                        emit_name = candidate;
                        break;
                    }
                }
            }
            let blobs = Self::emit_method_with_outlining(
                class.get_internal_name(),
                is_interface,
                m,
                &emit_name,
                field_map,
                super_map,
                &mut cp,
                &mut bootstrap_methods,
                code_attr_idx,
                smt_attr_idx,
                &mut outline_counter,
            )?;
            method_blobs.extend(blobs);
            if is_lifted_ctor
                && !is_interface
                && class
                    .get_super_constructors()
                    .is_none_or(|sigs| sigs.iter().any(|s| s.get_descriptor() == desc))
                && seen_methods.insert(("<init>".to_string(), desc.clone()))
            {
                method_blobs.push(Self::emit_delegating_ctor(
                    class,
                    Some(&emit_name),
                    m.get_signature().get_params(),
                    &desc,
                    &mut cp,
                    code_attr_idx,
                ));
            }
        }

        if !is_interface && let Some(signatures) = class.get_super_constructors() {
            for signature in signatures {
                let desc = signature.get_descriptor();
                if seen_methods.insert(("<init>".to_string(), desc.clone())) {
                    method_blobs.push(Self::emit_delegating_ctor(
                        class,
                        None,
                        signature.get_params(),
                        &desc,
                        &mut cp,
                        code_attr_idx,
                    ));
                }
            }
        }

        let mut class_attrs: Vec<(u16, Vec<u8>)> = Vec::new();
        if let Some(src) = class.get_source_file() {
            let attr_name = cp.add_utf8("SourceFile");
            let src_idx = cp.add_utf8(src);
            class_attrs.push((attr_name, src_idx.to_be_bytes().to_vec()));
        }
        if !bootstrap_methods.is_empty() {
            let bsm_attr_name = cp.add_utf8("BootstrapMethods");
            let mut body = Vec::new();
            body.extend_from_slice(&(bootstrap_methods.len() as u16).to_be_bytes());
            for bsm in &bootstrap_methods {
                body.extend_from_slice(&bsm.bsm_ref.to_be_bytes());
                body.extend_from_slice(&(bsm.args.len() as u16).to_be_bytes());
                for arg in &bsm.args {
                    body.extend_from_slice(&arg.to_be_bytes());
                }
            }
            class_attrs.push((bsm_attr_name, body));
        }

        let mut out = Vec::new();
        out.extend_from_slice(&0xCAFEBABEu32.to_be_bytes());
        out.extend_from_slice(&0u16.to_be_bytes());
        out.extend_from_slice(&major_version.to_be_bytes());
        cp.write_to(&mut out);

        out.extend_from_slice(&class.get_access_flags().to_be_bytes());
        out.extend_from_slice(&this_idx.to_be_bytes());
        out.extend_from_slice(&super_idx.to_be_bytes());

        out.extend_from_slice(&(iface_indices.len() as u16).to_be_bytes());
        for idx in iface_indices {
            out.extend_from_slice(&idx.to_be_bytes());
        }

        out.extend_from_slice(&(field_records.len() as u16).to_be_bytes());
        for (flags, name_idx, desc_idx) in field_records {
            out.extend_from_slice(&flags.to_be_bytes());
            out.extend_from_slice(&name_idx.to_be_bytes());
            out.extend_from_slice(&desc_idx.to_be_bytes());
            out.extend_from_slice(&0u16.to_be_bytes());
        }

        out.extend_from_slice(&(method_blobs.len() as u16).to_be_bytes());
        for blob in method_blobs {
            out.extend_from_slice(&blob);
        }

        out.extend_from_slice(&(class_attrs.len() as u16).to_be_bytes());
        for (name_idx, body) in class_attrs {
            out.extend_from_slice(&name_idx.to_be_bytes());
            out.extend_from_slice(&(body.len() as u32).to_be_bytes());
            out.extend_from_slice(&body);
        }

        Ok(EmittedClass::new(
            class.get_internal_name().to_string(),
            out,
        ))
    }

    fn emit_default_init(super_name: &str, cp: &mut ConstantPool, code_attr_idx: u16) -> Vec<u8> {
        let name_idx = cp.add_utf8("<init>");
        let desc_idx = cp.add_utf8("()V");
        let super_init = cp.add_methodref(super_name, "<init>", "()V");
        let mut code = Vec::new();
        code.push(0x2a);
        code.push(0xb7);
        code.extend_from_slice(&super_init.to_be_bytes());
        code.push(0xb1);
        Self::wrap_method_blob(
            0x0001,
            name_idx,
            desc_idx,
            code_attr_idx,
            1,
            1,
            &code,
            &[],
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_delegating_ctor(
        class: &JirClass,
        target_name: Option<&str>,
        params: &[JavaType],
        desc: &str,
        cp: &mut ConstantPool,
        code_attr_idx: u16,
    ) -> Vec<u8> {
        let forward_to_super = class.get_super_constructors().is_some();
        let name_idx = cp.add_utf8("<init>");
        let desc_idx = cp.add_utf8(desc);
        let super_desc = if forward_to_super { desc } else { "()V" };
        let super_init = cp.add_methodref(class.get_super_name(), "<init>", super_desc);
        let mut w = CodeWriter::new(100);
        let emit_args = |w: &mut CodeWriter, args: &[JavaType]| {
            w.emit_u8(0x2a, 1);
            let mut slot = 1;
            for p in args {
                w.emit_load_local(slot, p);
                slot += p.get_slot_size();
            }
            slot
        };
        let mut slot = emit_args(&mut w, if forward_to_super { params } else { &[] });
        w.emit_u8_u16(0xb7, super_init, -(slot as i32));
        if let Some(target_name) = target_name {
            let target_ref = cp.add_methodref(class.get_internal_name(), target_name, desc);
            slot = emit_args(&mut w, params);
            w.emit_u8_u16(0xb6, target_ref, -(slot as i32));
        }
        w.emit_u8(0xb1, 0);
        Self::wrap_method_blob(
            0x0001,
            name_idx,
            desc_idx,
            code_attr_idx,
            w.max_stack.max(slot + 2),
            slot,
            &w.code,
            &[],
            None,
        )
    }

    fn emit_clinit_chunked(
        owner: &str,
        is_interface: bool,
        fields: &[&FieldSpec],
        field_map: &ClassFieldMap,
        call_lifted_clinit: bool,
        cp: &mut ConstantPool,
        code_attr_idx: u16,
    ) -> Vec<Vec<u8>> {
        let mut chunks: Vec<(Vec<u8>, u16)> = Vec::new();
        let mut w = CodeWriter::new(1000);

        for f in fields {
            if w.code.len() > 28_000 {
                w.emit_u8(0xb1, 0);
                chunks.push((w.code, w.max_stack.max(6)));
                w = CodeWriter::new(1000);
            }
            let fty = f.get_java_type();
            let fref = cp.add_fieldref(owner, f.get_name(), &fty.get_descriptor());
            if let Some(init) = f.get_init_value() {
                match init {
                    StaticInitValue::Int(v) => {
                        w.emit_push_int(*v, cp);
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                    StaticInitValue::Long(v) => {
                        w.emit_push_long(*v, cp);
                        w.emit_u8_u16(0xb3, fref, -2);
                    }
                    StaticInitValue::Float(v) => {
                        w.emit_push_float(*v, cp);
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                    StaticInitValue::Double(v) => {
                        w.emit_push_double(*v, cp);
                        w.emit_u8_u16(0xb3, fref, -2);
                    }
                    StaticInitValue::String(s) => {
                        let sidx = cp.add_string(s);
                        w.emit_ldc(sidx, 1);
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                    StaticInitValue::SystemStream(stream) => {
                        let ty = stream.java_type();
                        let source = cp.add_fieldref(
                            "java/lang/System",
                            stream.field_name(),
                            &ty.get_descriptor(),
                        );
                        w.emit_u8_u16(0xb2, source, 1);
                        Self::emit_coerce_if_needed(&ty, fty, &mut w, cp);
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                    StaticInitValue::IntArray(vals) => {
                        w.emit_push_int(vals.len() as i32, cp);
                        w.emit_u8_u8(0xbc, 10, 0);
                        for (i, &v) in vals.iter().enumerate() {
                            w.emit_u8(0x59, 1);
                            w.emit_push_int(i as i32, cp);
                            w.emit_push_int(v, cp);
                            w.emit_u8(0x4f, -3);
                        }
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                    StaticInitValue::ByteArray(vals) => {
                        w.emit_push_int(vals.len() as i32, cp);
                        w.emit_u8_u8(0xbc, 8, 0);
                        for (i, &v) in vals.iter().enumerate() {
                            w.emit_u8(0x59, 1);
                            w.emit_push_int(i as i32, cp);
                            w.emit_push_int(v as i8 as i32, cp);
                            w.emit_u8(0x54, -3);
                        }
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                    StaticInitValue::Hydrated(val) => {
                        let produced = Self::emit_heap_graph_value(val, field_map, &mut w, cp);
                        Self::emit_coerce_if_needed(&produced, fty, &mut w, cp);
                        w.emit_u8_u16(0xb3, fref, -(fty.get_slot_size() as i32));
                    }
                    StaticInitValue::HeapBlob {
                        resource_name,
                        elem_type,
                    } => {
                        let res_path = format!("/{resource_name}");
                        let sidx = cp.add_string(&res_path);
                        w.emit_ldc(sidx, 1);
                        let (mname, mdesc, produced) = match elem_type {
                            JavaType::Int => (
                                "loadIntBlob",
                                "(Ljava/lang/String;)[I",
                                JavaType::Array(Box::new(JavaType::Int)),
                            ),
                            JavaType::Long => (
                                "loadLongBlob",
                                "(Ljava/lang/String;)[J",
                                JavaType::Array(Box::new(JavaType::Long)),
                            ),
                            JavaType::Double => (
                                "loadDoubleBlob",
                                "(Ljava/lang/String;)[D",
                                JavaType::Array(Box::new(JavaType::Double)),
                            ),
                            _ => (
                                "loadByteBlob",
                                "(Ljava/lang/String;)[B",
                                JavaType::Array(Box::new(JavaType::Byte)),
                            ),
                        };
                        let mref = cp.add_methodref(BRIDGE_CLASS_NAME, mname, mdesc);
                        w.emit_u8_u16(0xb8, mref, 0);
                        Self::emit_coerce_if_needed(&produced, fty, &mut w, cp);
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                    StaticInitValue::Null => {
                        w.emit_u8(0x01, 1);
                        w.emit_u8_u16(0xb3, fref, -1);
                    }
                }
            }
        }
        w.emit_u8(0xb1, 0);
        chunks.push((w.code, w.max_stack.max(6)));

        let desc_idx = cp.add_utf8("()V");
        if chunks.len() == 1 && !call_lifted_clinit {
            let name_idx = cp.add_utf8("<clinit>");
            let (code, max_stack) = chunks.pop().unwrap();
            return vec![Self::wrap_method_blob(
                0x0008,
                name_idx,
                desc_idx,
                code_attr_idx,
                max_stack,
                0,
                &code,
                &[],
                None,
            )];
        }

        let mut blobs = Vec::with_capacity(chunks.len() + 1);
        let mut driver = CodeWriter::new(1000);
        let helper_flags = if is_interface { 0x0009 } else { 0x000a };
        for (i, (code, max_stack)) in chunks.into_iter().enumerate() {
            let hname = format!("__g2b_clinit_{i}");
            let hname_idx = cp.add_utf8(&hname);
            blobs.push(Self::wrap_method_blob(
                helper_flags,
                hname_idx,
                desc_idx,
                code_attr_idx,
                max_stack,
                0,
                &code,
                &[],
                None,
            ));
            let mref = if is_interface {
                cp.add_interface_methodref(owner, &hname, "()V")
            } else {
                cp.add_methodref(owner, &hname, "()V")
            };
            driver.emit_u8_u16(0xb8, mref, 0);
        }
        if call_lifted_clinit {
            let lref = if is_interface {
                cp.add_interface_methodref(owner, "__g2b_lifted_clinit", "()V")
            } else {
                cp.add_methodref(owner, "__g2b_lifted_clinit", "()V")
            };
            driver.emit_u8_u16(0xb8, lref, 0);
        }
        driver.emit_u8(0xb1, 0);
        let clinit_name_idx = cp.add_utf8("<clinit>");
        blobs.push(Self::wrap_method_blob(
            0x0008,
            clinit_name_idx,
            desc_idx,
            code_attr_idx,
            2,
            0,
            &driver.code,
            &[],
            None,
        ));
        blobs
    }

    fn emit_heap_graph_value(
        val: &HeapGraphValue,
        field_map: &ClassFieldMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
    ) -> JavaType {
        match val {
            HeapGraphValue::Null | HeapGraphValue::OpaqueRef { .. } => {
                w.emit_u8(0x01, 1);
                JavaType::Null
            }
            HeapGraphValue::Int(v) => {
                w.emit_push_int(*v, cp);
                JavaType::Int
            }
            HeapGraphValue::Long(v) => {
                w.emit_push_long(*v, cp);
                JavaType::Long
            }
            HeapGraphValue::Bool(b) => {
                w.emit_push_int(i32::from(*b), cp);
                JavaType::Boolean
            }
            HeapGraphValue::Float(v) => {
                w.emit_push_float(*v, cp);
                JavaType::Float
            }
            HeapGraphValue::Double(v) => {
                w.emit_push_double(*v, cp);
                JavaType::Double
            }
            HeapGraphValue::String(s) => {
                let sidx = cp.add_string(s);
                w.emit_ldc(sidx, 1);
                JavaType::Object("java/lang/String".to_string())
            }
            HeapGraphValue::BoxedInt(v) => {
                w.emit_push_int(*v, cp);
                let m = cp.add_methodref("java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;");
                w.emit_u8_u16(0xb8, m, 0);
                JavaType::Object("java/lang/Integer".to_string())
            }
            HeapGraphValue::BoxedLong(v) => {
                w.emit_push_long(*v, cp);
                let m = cp.add_methodref("java/lang/Long", "valueOf", "(J)Ljava/lang/Long;");
                w.emit_u8_u16(0xb8, m, -1);
                JavaType::Object("java/lang/Long".to_string())
            }
            HeapGraphValue::BoxedBool(b) => {
                w.emit_push_int(i32::from(*b), cp);
                let m = cp.add_methodref("java/lang/Boolean", "valueOf", "(Z)Ljava/lang/Boolean;");
                w.emit_u8_u16(0xb8, m, 0);
                JavaType::Object("java/lang/Boolean".to_string())
            }
            HeapGraphValue::BoxedDouble(v) => {
                w.emit_push_double(*v, cp);
                let m = cp.add_methodref("java/lang/Double", "valueOf", "(D)Ljava/lang/Double;");
                w.emit_u8_u16(0xb8, m, -1);
                JavaType::Object("java/lang/Double".to_string())
            }
            HeapGraphValue::BoxedFloat(v) => {
                w.emit_push_float(*v, cp);
                let m = cp.add_methodref("java/lang/Float", "valueOf", "(F)Ljava/lang/Float;");
                w.emit_u8_u16(0xb8, m, 0);
                JavaType::Object("java/lang/Float".to_string())
            }
            HeapGraphValue::ClassRef(cls) => {
                let cidx = cp.add_class(cls);
                w.emit_ldc(cidx, 1);
                JavaType::Object("java/lang/Class".to_string())
            }
            HeapGraphValue::IntArray(vals) => {
                w.emit_push_int(vals.len() as i32, cp);
                w.emit_u8_u8(0xbc, 10, 0);
                for (i, &v) in vals.iter().enumerate() {
                    if v != 0 {
                        w.emit_u8(0x59, 1);
                        w.emit_push_int(i as i32, cp);
                        w.emit_push_int(v, cp);
                        w.emit_u8(0x4f, -3);
                    }
                }
                JavaType::Array(Box::new(JavaType::Int))
            }
            HeapGraphValue::LongArray(vals) => {
                w.emit_push_int(vals.len() as i32, cp);
                w.emit_u8_u8(0xbc, 11, 0);
                for (i, &v) in vals.iter().enumerate() {
                    if v != 0 {
                        w.emit_u8(0x59, 1);
                        w.emit_push_int(i as i32, cp);
                        w.emit_push_long(v, cp);
                        w.emit_u8(0x50, -4);
                    }
                }
                JavaType::Array(Box::new(JavaType::Long))
            }
            HeapGraphValue::ByteArray(vals) => {
                w.emit_push_int(vals.len() as i32, cp);
                w.emit_u8_u8(0xbc, 8, 0);
                for (i, &v) in vals.iter().enumerate() {
                    if v != 0 {
                        w.emit_u8(0x59, 1);
                        w.emit_push_int(i as i32, cp);
                        w.emit_push_int(v as i8 as i32, cp);
                        w.emit_u8(0x54, -3);
                    }
                }
                JavaType::Array(Box::new(JavaType::Byte))
            }
            HeapGraphValue::DoubleArray(vals) => {
                w.emit_push_int(vals.len() as i32, cp);
                w.emit_u8_u8(0xbc, 7, 0);
                for (i, &v) in vals.iter().enumerate() {
                    if v.to_bits() != 0 {
                        w.emit_u8(0x59, 1);
                        w.emit_push_int(i as i32, cp);
                        w.emit_push_double(v, cp);
                        w.emit_u8(0x52, -4);
                    }
                }
                JavaType::Array(Box::new(JavaType::Double))
            }
            HeapGraphValue::ObjectArray {
                elem_class,
                elements,
            } => {
                let sanitized = sanitize_internal_name(elem_class);
                let target_cls = if field_map.contains_key(&sanitized)
                    || sanitized.starts_with("java/")
                    || sanitized.starts_with('[')
                {
                    sanitized.as_str()
                } else {
                    "java/lang/Object"
                };
                w.emit_push_int(elements.len() as i32, cp);
                let cidx = cp.add_class(target_cls);
                w.emit_u8_u16(0xbd, cidx, 0);
                let elem_ty = JavaType::Object(target_cls.to_string());
                for (i, elem) in elements.iter().enumerate() {
                    if matches!(elem, HeapGraphValue::Null) {
                        continue;
                    }
                    w.emit_u8(0x59, 1);
                    w.emit_push_int(i as i32, cp);
                    let prod = Self::emit_heap_graph_value(elem, field_map, w, cp);
                    Self::emit_coerce_if_needed(&prod, &elem_ty, w, cp);
                    w.emit_u8(0x53, -3);
                }
                JavaType::Array(Box::new(elem_ty))
            }
            HeapGraphValue::HashMap { entries } => {
                let cidx = cp.add_class("java/util/HashMap");
                let init_ref = cp.add_methodref("java/util/HashMap", "<init>", "()V");
                let put_ref = cp.add_methodref(
                    "java/util/HashMap",
                    "put",
                    "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
                );
                w.emit_u8_u16(0xbb, cidx, 1);
                w.emit_u8(0x59, 1);
                w.emit_u8_u16(0xb7, init_ref, -1);
                for (k, v) in entries {
                    w.emit_u8(0x59, 1);
                    let kt = Self::emit_heap_graph_value(k, field_map, w, cp);
                    Self::emit_box_if_primitive(&kt, w, cp);
                    let vt = Self::emit_heap_graph_value(v, field_map, w, cp);
                    Self::emit_box_if_primitive(&vt, w, cp);
                    w.emit_u8_u16(0xb6, put_ref, -2);
                    w.emit_u8(0x57, -1);
                }
                JavaType::Object("java/util/HashMap".to_string())
            }
            HeapGraphValue::ArrayList { elements } => {
                let cidx = cp.add_class("java/util/ArrayList");
                let init_ref = cp.add_methodref("java/util/ArrayList", "<init>", "()V");
                let add_ref =
                    cp.add_methodref("java/util/ArrayList", "add", "(Ljava/lang/Object;)Z");
                w.emit_u8_u16(0xbb, cidx, 1);
                w.emit_u8(0x59, 1);
                w.emit_u8_u16(0xb7, init_ref, -1);
                for elem in elements {
                    w.emit_u8(0x59, 1);
                    let et = Self::emit_heap_graph_value(elem, field_map, w, cp);
                    Self::emit_box_if_primitive(&et, w, cp);
                    w.emit_u8_u16(0xb6, add_ref, -1);
                    w.emit_u8(0x57, -1);
                }
                JavaType::Object("java/util/ArrayList".to_string())
            }
            HeapGraphValue::HashSet { elements } => {
                let cidx = cp.add_class("java/util/HashSet");
                let init_ref = cp.add_methodref("java/util/HashSet", "<init>", "()V");
                let add_ref = cp.add_methodref("java/util/HashSet", "add", "(Ljava/lang/Object;)Z");
                w.emit_u8_u16(0xbb, cidx, 1);
                w.emit_u8(0x59, 1);
                w.emit_u8_u16(0xb7, init_ref, -1);
                for elem in elements {
                    w.emit_u8(0x59, 1);
                    let et = Self::emit_heap_graph_value(elem, field_map, w, cp);
                    Self::emit_box_if_primitive(&et, w, cp);
                    w.emit_u8_u16(0xb6, add_ref, -1);
                    w.emit_u8(0x57, -1);
                }
                JavaType::Object("java/util/HashSet".to_string())
            }
            HeapGraphValue::EnumConstant {
                enum_class,
                prim_words,
                ref_fields,
                ..
            } => Self::emit_hydrated_instance(enum_class, prim_words, ref_fields, field_map, w, cp),
            HeapGraphValue::UserObject {
                class_name,
                prim_words,
                ref_fields,
                ..
            } => Self::emit_hydrated_instance(class_name, prim_words, ref_fields, field_map, w, cp),
        }
    }

    fn emit_hydrated_instance(
        class_name: &str,
        prim_words: &[(usize, u32)],
        ref_fields: &[(usize, HeapGraphValue)],
        field_map: &ClassFieldMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
    ) -> JavaType {
        let sanitized = sanitize_internal_name(class_name);
        let Some(declared_fields) = field_map.get(&sanitized) else {
            w.emit_u8(0x01, 1);
            return JavaType::Null;
        };

        let cidx = cp.add_class(&sanitized);
        let init_ref = cp.add_methodref(&sanitized, "<init>", "()V");
        w.emit_u8_u16(0xbb, cidx, 1);
        w.emit_u8(0x59, 1);
        w.emit_u8_u16(0xb7, init_ref, -1);

        let prim_lookup: HashMap<usize, u32> = prim_words.iter().copied().collect();
        let ref_lookup: HashMap<usize, &HeapGraphValue> =
            ref_fields.iter().map(|(off, v)| (*off, v)).collect();

        let mut sorted_offs: Vec<usize> = declared_fields.keys().copied().collect();
        sorted_offs.sort();

        for off in sorted_offs {
            let (fname, fty) = &declared_fields[&off];
            let fref = cp.add_fieldref(&sanitized, fname, &fty.get_descriptor());
            if fty.is_reference() {
                if let Some(val) = ref_lookup.get(&off) {
                    w.emit_u8(0x59, 1);
                    let prod = Self::emit_heap_graph_value(val, field_map, w, cp);
                    Self::emit_coerce_if_needed(&prod, fty, w, cp);
                    w.emit_u8_u16(0xb5, fref, -2);
                }
            } else if *fty == JavaType::Long {
                let lo = prim_lookup.get(&off).copied().unwrap_or(0) as u64;
                let hi = prim_lookup.get(&(off + 4)).copied().unwrap_or(0) as u64;
                let bits = lo | (hi << 32);
                if bits != 0 {
                    w.emit_u8(0x59, 1);
                    w.emit_push_long(bits as i64, cp);
                    w.emit_u8_u16(0xb5, fref, -3);
                }
            } else if *fty == JavaType::Double {
                let lo = prim_lookup.get(&off).copied().unwrap_or(0) as u64;
                let hi = prim_lookup.get(&(off + 4)).copied().unwrap_or(0) as u64;
                let bits = lo | (hi << 32);
                if bits != 0 {
                    w.emit_u8(0x59, 1);
                    w.emit_push_double(f64::from_bits(bits), cp);
                    w.emit_u8_u16(0xb5, fref, -3);
                }
            } else if *fty == JavaType::Float {
                let bits = prim_lookup.get(&off).copied().unwrap_or(0);
                if bits != 0 {
                    w.emit_u8(0x59, 1);
                    w.emit_push_float(f32::from_bits(bits), cp);
                    w.emit_u8_u16(0xb5, fref, -2);
                }
            } else if matches!(
                fty,
                JavaType::Boolean | JavaType::Byte | JavaType::Char | JavaType::Short
            ) {
                let aligned = off & !3;
                let shift = ((off & 3) * 8) as u32;
                let word = prim_lookup.get(&aligned).copied().unwrap_or(0);
                let val = match fty {
                    JavaType::Boolean => ((word >> shift) & 1) as i32,
                    JavaType::Byte => ((word >> shift) as u8 as i8) as i32,
                    JavaType::Char => ((word >> shift) & 0xFFFF) as i32,
                    JavaType::Short => ((word >> shift) as u16 as i16) as i32,
                    _ => 0,
                };
                if val != 0 {
                    w.emit_u8(0x59, 1);
                    w.emit_push_int(val, cp);
                    w.emit_u8_u16(0xb5, fref, -2);
                }
            } else if let Some(&raw) = prim_lookup.get(&off)
                && raw != 0
            {
                w.emit_u8(0x59, 1);
                w.emit_push_int(raw as i32, cp);
                w.emit_u8_u16(0xb5, fref, -2);
            }
        }

        JavaType::Object(sanitized)
    }

    fn emit_box_if_primitive(ty: &JavaType, w: &mut CodeWriter, cp: &mut ConstantPool) {
        match ty {
            JavaType::Int | JavaType::Short | JavaType::Byte | JavaType::Char => {
                let m = cp.add_methodref("java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;");
                w.emit_u8_u16(0xb8, m, 0);
            }
            JavaType::Boolean => {
                let m = cp.add_methodref("java/lang/Boolean", "valueOf", "(Z)Ljava/lang/Boolean;");
                w.emit_u8_u16(0xb8, m, 0);
            }
            JavaType::Long => {
                let m = cp.add_methodref("java/lang/Long", "valueOf", "(J)Ljava/lang/Long;");
                w.emit_u8_u16(0xb8, m, -1);
            }
            JavaType::Float => {
                let m = cp.add_methodref("java/lang/Float", "valueOf", "(F)Ljava/lang/Float;");
                w.emit_u8_u16(0xb8, m, 0);
            }
            JavaType::Double => {
                let m = cp.add_methodref("java/lang/Double", "valueOf", "(D)Ljava/lang/Double;");
                w.emit_u8_u16(0xb8, m, -1);
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_method_with_outlining(
        owner_internal: &str,
        is_interface: bool,
        method: &JirMethod,
        emit_name: &str,
        field_map: &ClassFieldMap,
        super_map: &ClassSuperMap,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
        code_attr_idx: u16,
        smt_attr_idx: u16,
        outline_counter: &mut usize,
    ) -> JvmResult<Vec<Vec<u8>>> {
        let bsm_mark = bsms.len();
        match Self::emit_method_raw(
            owner_internal,
            is_interface,
            method,
            emit_name,
            field_map,
            super_map,
            cp,
            bsms,
            code_attr_idx,
            smt_attr_idx,
        ) {
            Ok(blob) => return Ok(vec![blob]),
            Err(JvmError::Emit(msg)) if msg.contains("64KB") => {
                bsms.truncate(bsm_mark);
            }
            Err(e) => return Err(e),
        }

        let mut pending: VecDeque<(JirMethod, String)> = VecDeque::new();
        pending.push_back((method.clone(), emit_name.to_string()));
        let mut blobs = Vec::new();
        let mut splits = 0usize;

        while let Some((cur_m, cur_name)) = pending.pop_front() {
            let mark = bsms.len();
            match Self::emit_method_raw(
                owner_internal,
                is_interface,
                &cur_m,
                &cur_name,
                field_map,
                super_map,
                cp,
                bsms,
                code_attr_idx,
                smt_attr_idx,
            ) {
                Ok(blob) => blobs.push(blob),
                Err(JvmError::Emit(msg)) if msg.contains("64KB") => {
                    bsms.truncate(mark);
                    if splits < 32
                        && let Some((reduced, helper)) = MethodOutliner::split_once(
                            owner_internal,
                            is_interface,
                            &cur_m,
                            outline_counter,
                        )
                    {
                        splits += 1;
                        let hname = helper.get_name().to_string();
                        pending.push_back((reduced, cur_name));
                        pending.push_back((helper, hname));
                        continue;
                    }
                    let name_idx = cp.add_utf8(&cur_name);
                    let desc_idx = cp.add_utf8(&cur_m.get_signature().get_descriptor());
                    blobs.push(Self::emit_oversized_stub_method(
                        &cur_m,
                        name_idx,
                        desc_idx,
                        &msg,
                        cp,
                        code_attr_idx,
                    ));
                }
                Err(e) => return Err(e),
            }
        }
        Ok(blobs)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_method_raw(
        owner_internal: &str,
        is_interface: bool,
        method: &JirMethod,
        emit_name: &str,
        field_map: &ClassFieldMap,
        super_map: &ClassSuperMap,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
        code_attr_idx: u16,
        smt_attr_idx: u16,
    ) -> JvmResult<Vec<u8>> {
        let name_idx = cp.add_utf8(emit_name);
        let desc_idx = cp.add_utf8(&method.get_signature().get_descriptor());

        if (method.get_access_flags() & 0x0400) != 0 && method.get_blocks().is_empty() {
            let abs_flags = if is_interface {
                0x0401
            } else {
                method.get_access_flags()
            };
            return Ok(Self::wrap_abstract_method_blob(
                abs_flags, name_idx, desc_idx,
            ));
        }

        let effective_flags = if is_interface && emit_name != "<clinit>" {
            (method.get_access_flags() & 0x0008) | 0x0001
        } else {
            method.get_access_flags()
        };

        let bsm_mark = bsms.len();
        match Self::emit_method_with_width(
            owner_internal,
            method,
            effective_flags,
            name_idx,
            desc_idx,
            field_map,
            super_map,
            cp,
            bsms,
            code_attr_idx,
            smt_attr_idx,
            false,
        ) {
            Ok(blob) => Ok(blob),
            Err(JvmError::Emit(msg)) if msg.contains("exceeds i16") => {
                bsms.truncate(bsm_mark);
                Self::emit_method_with_width(
                    owner_internal,
                    method,
                    effective_flags,
                    name_idx,
                    desc_idx,
                    field_map,
                    super_map,
                    cp,
                    bsms,
                    code_attr_idx,
                    smt_attr_idx,
                    true,
                )
            }
            Err(e) => Err(e),
        }
    }

    fn emit_oversized_stub_method(
        method: &JirMethod,
        name_idx: u16,
        desc_idx: u16,
        reason: &str,
        cp: &mut ConstantPool,
        code_attr_idx: u16,
    ) -> Vec<u8> {
        let mut w = CodeWriter::new(100);
        let ex_cls = cp.add_class("java/lang/UnsupportedOperationException");
        let ex_init = cp.add_methodref(
            "java/lang/UnsupportedOperationException",
            "<init>",
            "(Ljava/lang/String;)V",
        );
        let msg_idx = cp.add_string(reason);
        w.emit_u8_u16(0xbb, ex_cls, 1);
        w.emit_u8(0x59, 1);
        w.emit_ldc(msg_idx, 1);
        w.emit_u8_u16(0xb7, ex_init, -2);
        w.emit_u8(0xbf, -1);

        let mut param_slots: u16 = u16::from(!method.get_signature().is_static());
        for p in method.get_signature().get_params() {
            param_slots += p.get_slot_size();
        }
        Self::wrap_method_blob(
            method.get_access_flags(),
            name_idx,
            desc_idx,
            code_attr_idx,
            4,
            param_slots.max(1),
            &w.code,
            &[],
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_method_with_width(
        owner_internal: &str,
        method: &JirMethod,
        effective_flags: u16,
        name_idx: u16,
        desc_idx: u16,
        field_map: &ClassFieldMap,
        super_map: &ClassSuperMap,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
        code_attr_idx: u16,
        smt_attr_idx: u16,
        wide_branches: bool,
    ) -> JvmResult<Vec<u8>> {
        let sig = method.get_signature();
        let mut initial_vtypes: Vec<VerificationType> = Vec::new();
        let mut sig_param_slots: u16 = 0;
        if !sig.is_static() {
            initial_vtypes.push(VerificationType::Object(cp.add_class(owner_internal)));
            sig_param_slots += 1;
        }
        for p in sig.get_params() {
            initial_vtypes.push(VerificationType::from_java_type(p, cp));
            sig_param_slots += p.get_slot_size();
        }

        let blocks = method.get_blocks();
        let mut normal_targets: HashSet<u32> = HashSet::new();
        for blk in blocks {
            Self::collect_term_targets(blk.get_terminator(), &mut normal_targets);
        }

        let mut try_blocks: HashSet<u32> = HashSet::new();
        let mut handler_blocks: HashSet<u32> = HashSet::new();
        let mut self_try_blocks: HashSet<u32> = HashSet::new();
        let mut handler_catch_types: HashMap<u32, Vec<Option<String>>> = HashMap::new();
        for h in method.get_exception_handlers() {
            let tb = h.get_try_block().0;
            let hb = h.get_handler_block().0;
            try_blocks.insert(tb);
            handler_blocks.insert(hb);
            if tb == hb {
                self_try_blocks.insert(tb);
            }
            handler_catch_types
                .entry(hb)
                .or_default()
                .push(h.get_catch_type().map(|s| s.to_string()));
        }

        let b0_id_opt = blocks.first().map(|b| b.get_id().0);
        let mut direct_handlers: HashMap<u32, Option<String>> = HashMap::new();
        for (hb, types) in &handler_catch_types {
            if b0_id_opt != Some(*hb)
                && !normal_targets.contains(hb)
                && let Some(first) = types.first()
                && types.iter().all(|t| t == first)
            {
                direct_handlers.insert(*hb, first.clone());
            }
        }

        let n_blocks = blocks.len();
        let bid_to_idx: HashMap<u32, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id().0, i))
            .collect();

        let mut uses = HashMap::<u32, (usize, usize)>::new();
        let mut record_ref = |id: u32, weight: usize| {
            let first = uses.len();
            uses.entry(id).or_insert((first, 0)).1 += weight;
        };

        for blk in blocks {
            if let Some(c) = blk.get_exception_catch_local() {
                record_ref(c.0, 1);
            }
            let mut terminated_by_stub = false;
            for stmt in blk.get_stmts() {
                if matches!(stmt, JirStmt::DiagnosticStub { .. }) {
                    terminated_by_stub = true;
                    break;
                }
                if let JirStmt::Assign { dst, expr } = stmt
                    && Self::match_iinc(dst.0, expr).is_some()
                {
                    // iinc already includes its slot operand.
                    record_ref(dst.0, 0);
                    continue;
                }
                let mut reads = Vec::new();
                let def = Self::collect_stmt_local_reads_def(stmt, &mut reads);
                for r in reads {
                    record_ref(r, 1);
                }
                if let Some(d) = def {
                    record_ref(d, 1);
                }
            }
            if !terminated_by_stub {
                let mut treads = Vec::new();
                Self::collect_term_local_reads(blk.get_terminator(), &mut treads);
                for r in treads {
                    record_ref(r, 1);
                }
            }
        }

        let mut local_slots: HashMap<u32, (u16, JavaType)> = HashMap::new();
        let mut slot_vtypes: Vec<(u16, u16, VerificationType, u32)> = Vec::new();
        let mut param_id_set: HashSet<u32> = HashSet::new();
        let mut next_slot: u16 = 0;

        let mut param_locals: Vec<&JirLocal> = method
            .get_locals()
            .iter()
            .filter(|l| l.is_param())
            .collect();
        param_locals.sort_by_key(|l| l.get_id().0);

        let mut non_param_locals: Vec<&JirLocal> = method
            .get_locals()
            .iter()
            .filter(|l| !l.is_param() && uses.contains_key(&l.get_id().0))
            .collect();
        non_param_locals.sort_by_key(|l| uses[&l.get_id().0].0);

        for loc in param_locals {
            let ty = loc.get_java_type().clone();
            let slot = next_slot;
            let sz = ty.get_slot_size();
            let vt = VerificationType::from_java_type(&ty, cp);
            param_id_set.insert(loc.get_id().0);
            local_slots.insert(loc.get_id().0, (slot, ty));
            slot_vtypes.push((slot, sz, vt, loc.get_id().0));
            next_slot += sz;
        }
        slots::prefer_short_opcodes(&mut non_param_locals, next_slot, &uses);
        for loc in non_param_locals {
            let ty = loc.get_java_type().clone();
            let slot = next_slot;
            let sz = ty.get_slot_size();
            let vt = VerificationType::from_java_type(&ty, cp);
            local_slots.insert(loc.get_id().0, (slot, ty));
            slot_vtypes.push((slot, sz, vt, loc.get_id().0));
            next_slot += sz;
        }
        let max_locals = next_slot.max(sig_param_slots);

        let mut normal_succs: Vec<Vec<usize>> = vec![Vec::new(); n_blocks];
        for (bi, blk) in blocks.iter().enumerate() {
            let mut ts = HashSet::new();
            Self::collect_term_targets(blk.get_terminator(), &mut ts);
            for t in ts {
                if let Some(&ti) = bid_to_idx.get(&t) {
                    normal_succs[bi].push(ti);
                }
            }
        }
        let mut try_to_handlers: Vec<Vec<usize>> = vec![Vec::new(); n_blocks];
        for h in method.get_exception_handlers() {
            if let (Some(&ti), Some(&hi)) = (
                bid_to_idx.get(&h.get_try_block().0),
                bid_to_idx.get(&h.get_handler_block().0),
            ) && !try_to_handlers[ti].contains(&hi)
            {
                try_to_handlers[ti].push(hi);
            }
        }

        let mut live_in: Vec<HashSet<u32>> = vec![HashSet::new(); n_blocks];
        let mut live_out: Vec<HashSet<u32>> = vec![HashSet::new(); n_blocks];
        for _ in 0..64 {
            let mut changed = false;
            for bi in (0..n_blocks).rev() {
                let mut out: HashSet<u32> = HashSet::new();
                for &si in &normal_succs[bi] {
                    out.extend(live_in[si].iter().copied());
                }
                let mut eh_live: HashSet<u32> = HashSet::new();
                for &hi in &try_to_handlers[bi] {
                    let c_opt = blocks[hi].get_exception_catch_local().map(|l| l.0);
                    for &v in &live_in[hi] {
                        if Some(v) != c_opt {
                            eh_live.insert(v);
                        }
                    }
                }
                let mut cur = out.clone();
                let mut end_stmt = blocks[bi].get_stmts().len();
                for (si, stmt) in blocks[bi].get_stmts().iter().enumerate() {
                    if matches!(stmt, JirStmt::DiagnosticStub { .. }) {
                        end_stmt = si;
                        break;
                    }
                }
                if end_stmt == blocks[bi].get_stmts().len() {
                    let mut treads = Vec::new();
                    Self::collect_term_local_reads(blocks[bi].get_terminator(), &mut treads);
                    cur.extend(treads);
                } else {
                    cur.clear();
                }
                if !eh_live.is_empty() {
                    cur.extend(eh_live.iter().copied());
                }
                for stmt in blocks[bi].get_stmts()[..end_stmt].iter().rev() {
                    let mut reads = Vec::new();
                    let def = Self::collect_stmt_local_reads_def(stmt, &mut reads);
                    if let Some(d) = def {
                        cur.remove(&d);
                    }
                    cur.extend(reads);
                    if !eh_live.is_empty() {
                        cur.extend(eh_live.iter().copied());
                    }
                }
                let bid = blocks[bi].get_id().0;
                if direct_handlers.contains_key(&bid)
                    && let Some(c) = blocks[bi].get_exception_catch_local()
                {
                    cur.remove(&c.0);
                }
                if cur != live_in[bi] || out != live_out[bi] {
                    live_in[bi] = cur;
                    live_out[bi] = out;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut entry_init_ids: HashSet<u32> = HashSet::new();
        let mut def_in: Vec<Option<HashSet<u32>>> = vec![None; n_blocks];
        let mut def_out: Vec<Option<HashSet<u32>>> = vec![None; n_blocks];

        for _pass in 0..3 {
            def_in = vec![None; n_blocks];
            def_out = vec![None; n_blocks];
            if n_blocks > 0 {
                let mut init0 = param_id_set.clone();
                init0.extend(entry_init_ids.iter().copied());
                def_in[0] = Some(init0);
            }
            for _ in 0..64 {
                let mut changed = false;
                for bi in 0..n_blocks {
                    let Some(in_set) = def_in[bi].clone() else {
                        continue;
                    };
                    let bid = blocks[bi].get_id().0;
                    let mut cur = in_set.clone();
                    if direct_handlers.contains_key(&bid)
                        && let Some(c) = blocks[bi].get_exception_catch_local()
                    {
                        cur.insert(c.0);
                    }
                    let mut terminated_by_stub = false;
                    for stmt in blocks[bi].get_stmts() {
                        if matches!(stmt, JirStmt::DiagnosticStub { .. }) {
                            terminated_by_stub = true;
                            break;
                        }
                        let mut reads = Vec::new();
                        if let Some(d) = Self::collect_stmt_local_reads_def(stmt, &mut reads) {
                            cur.insert(d);
                        }
                    }
                    if def_out[bi].as_ref() != Some(&cur) {
                        def_out[bi] = Some(cur.clone());
                        changed = true;
                    }
                    if !terminated_by_stub {
                        for &si in &normal_succs[bi] {
                            match &mut def_in[si] {
                                None => {
                                    def_in[si] = Some(cur.clone());
                                    changed = true;
                                }
                                Some(existing) => {
                                    let before = existing.len();
                                    existing.retain(|v| cur.contains(v));
                                    if existing.len() != before {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    for &hi in &try_to_handlers[bi] {
                        let hbid = blocks[hi].get_id().0;
                        let mut eh_set = in_set.clone();
                        if !direct_handlers.contains_key(&hbid)
                            && let Some(c) = blocks[hi].get_exception_catch_local()
                        {
                            eh_set.insert(c.0);
                        }
                        match &mut def_in[hi] {
                            None => {
                                def_in[hi] = Some(eh_set);
                                changed = true;
                            }
                            Some(existing) => {
                                let before = existing.len();
                                existing.retain(|v| eh_set.contains(v));
                                if existing.len() != before {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }

            let prev_init_len = entry_init_ids.len();
            for bi in 0..n_blocks {
                let Some(in_set) = def_in[bi].as_ref() else {
                    continue;
                };
                let bid = blocks[bi].get_id().0;
                let direct_c = if direct_handlers.contains_key(&bid) {
                    blocks[bi].get_exception_catch_local().map(|l| l.0)
                } else {
                    None
                };
                for &v in &live_in[bi] {
                    if !param_id_set.contains(&v) && Some(v) != direct_c && !in_set.contains(&v) {
                        entry_init_ids.insert(v);
                    }
                }
                for &hi in &try_to_handlers[bi] {
                    let hc = blocks[hi].get_exception_catch_local().map(|l| l.0);
                    for &v in &live_in[hi] {
                        if !param_id_set.contains(&v) && Some(v) != hc && !in_set.contains(&v) {
                            entry_init_ids.insert(v);
                        }
                    }
                }
                let mut cur = in_set.clone();
                if let Some(c) = direct_c {
                    cur.insert(c);
                }
                let mut terminated_by_stub = false;
                for stmt in blocks[bi].get_stmts() {
                    if matches!(stmt, JirStmt::DiagnosticStub { .. }) {
                        terminated_by_stub = true;
                        break;
                    }
                    let mut reads = Vec::new();
                    let def = Self::collect_stmt_local_reads_def(stmt, &mut reads);
                    for r in reads {
                        if !param_id_set.contains(&r) && !cur.contains(&r) {
                            entry_init_ids.insert(r);
                        }
                    }
                    if let Some(d) = def {
                        cur.insert(d);
                    }
                }
                if !terminated_by_stub {
                    let mut treads = Vec::new();
                    Self::collect_term_local_reads(blocks[bi].get_terminator(), &mut treads);
                    for r in treads {
                        if !param_id_set.contains(&r) && !cur.contains(&r) {
                            entry_init_ids.insert(r);
                        }
                    }
                }
            }
            if entry_init_ids.len() == prev_init_len {
                break;
            }
        }

        let mut entry_zero_init: Vec<(u16, JavaType)> = entry_init_ids
            .iter()
            .filter_map(|id| local_slots.get(id).cloned())
            .collect();
        entry_zero_init.sort_by_key(|(slot, _)| *slot);

        let fallback_active: HashSet<u32> = param_id_set.union(&entry_init_ids).copied().collect();
        let fallback_vtypes =
            Self::build_frame_locals(&slot_vtypes, &param_id_set, &fallback_active);

        let first_synth_label = (blocks.len() as u32) + 100;
        let mut w = CodeWriter::new(first_synth_label).with_wide_branches(wide_branches);

        for (slot, ty) in &entry_zero_init {
            Self::emit_default_value(ty, &mut w);
            w.emit_store_local(*slot, ty);
        }

        let throwable_cls_idx = cp.add_class("java/lang/Throwable");
        let mut block_ranges: HashMap<u32, (usize, usize)> = HashMap::new();
        let mut block_catch_locals: HashMap<u32, Option<u32>> = HashMap::new();
        let mut pc_frame_locals: HashMap<usize, Vec<VerificationType>> = HashMap::new();
        let mut after_unconditional_pcs: Vec<usize> = Vec::new();
        let mut direct_handler_pcs: HashMap<u32, u16> = HashMap::new();
        let mut direct_handler_frames: Vec<(usize, u16)> = Vec::new();
        let method_ret_ty = sig.get_return_type();
        let mut prev_fell_through = true;

        for (bi, blk) in blocks.iter().enumerate() {
            let bid = blk.get_id().0;
            let start_pc = w.code.len();
            if bi > 0 && !prev_fell_through {
                after_unconditional_pcs.push(start_pc);
            }
            w.bind_label(bid);
            block_catch_locals.insert(bid, blk.get_exception_catch_local().map(|l| l.0));

            let blk_active_in: HashSet<u32> = if let Some(ref din) = def_in[bi] {
                let direct_c = if direct_handlers.contains_key(&bid) {
                    blk.get_exception_catch_local().map(|l| l.0)
                } else {
                    None
                };
                din.iter()
                    .copied()
                    .filter(|v| {
                        param_id_set.contains(v)
                            || (live_in[bi].contains(v) && Some(*v) != direct_c)
                    })
                    .collect()
            } else {
                fallback_active.clone()
            };
            let start_vtypes =
                Self::build_frame_locals(&slot_vtypes, &param_id_set, &blk_active_in);
            pc_frame_locals.insert(start_pc, start_vtypes);

            let mut cur_def: HashSet<u32> = blk_active_in;

            if let Some(catch_opt) = direct_handlers.get(&bid) {
                let stack_cls_idx = match catch_opt {
                    Some(cls) => cp.add_class(cls),
                    None => throwable_cls_idx,
                };
                direct_handler_pcs.insert(bid, start_pc as u16);
                direct_handler_frames.push((start_pc, stack_cls_idx));
                w.adjust_stack(1);
                if let Some(loc_id) = blk.get_exception_catch_local() {
                    if let Some((slot, ty)) = local_slots.get(&loc_id.0) {
                        w.emit_store_local(*slot, ty);
                        cur_def.insert(loc_id.0);
                    } else {
                        w.emit_u8(0x57, -1);
                    }
                } else {
                    w.emit_u8(0x57, -1);
                }
            }

            let mut terminated_by_stub = false;
            for stmt in blk.get_stmts() {
                if matches!(
                    stmt,
                    JirStmt::Assign {
                        expr: JirExpr::Select { .. },
                        ..
                    }
                ) {
                    w.cur_frame_locals =
                        Self::build_frame_locals(&slot_vtypes, &param_id_set, &cur_def);
                }
                Self::emit_stmt(
                    stmt,
                    &local_slots,
                    &slot_vtypes,
                    &param_id_set,
                    &mut cur_def,
                    field_map,
                    super_map,
                    &mut w,
                    cp,
                    bsms,
                )?;
                if matches!(stmt, JirStmt::DiagnosticStub { .. }) {
                    terminated_by_stub = true;
                    break;
                }
                let mut tmp_reads = Vec::new();
                if let Some(d) = Self::collect_stmt_local_reads_def(stmt, &mut tmp_reads) {
                    cur_def.insert(d);
                }
            }
            let next_block_id = blocks.get(bi + 1).map(|b| b.get_id().0);
            if !terminated_by_stub {
                if wide_branches {
                    w.cur_frame_locals =
                        Self::build_frame_locals(&slot_vtypes, &param_id_set, &cur_def);
                }
                Self::emit_terminator(
                    blk.get_terminator(),
                    next_block_id,
                    method_ret_ty,
                    &local_slots,
                    super_map,
                    &mut w,
                    cp,
                    bsms,
                )?;
            }
            prev_fell_through = !terminated_by_stub
                && match blk.get_terminator() {
                    JirTerminator::Goto(t) => next_block_id == Some(t.0),
                    JirTerminator::CondBranch {
                        true_target,
                        false_target,
                        ..
                    } => {
                        next_block_id == Some(true_target.0)
                            || next_block_id == Some(false_target.0)
                    }
                    _ => false,
                };
            let end_pc = w.code.len();
            block_ranges.insert(bid, (start_pc, end_pc));
        }

        let mut exception_table: Vec<(u16, u16, u16, u16)> = Vec::new();
        let mut stub_handler_frames: Vec<(usize, u16)> = Vec::new();
        let mut stub_cache: HashMap<(u32, u16), u16> = HashMap::new();
        let mut stub_try_indices: HashMap<(u32, u16), Vec<usize>> = HashMap::new();
        for handler in method.get_exception_handlers() {
            let t_bid = handler.get_try_block().0;
            let h_bid = handler.get_handler_block().0;
            let Some(&(try_start, try_end)) = block_ranges.get(&t_bid) else {
                continue;
            };
            if !block_ranges.contains_key(&h_bid) || try_start >= try_end {
                continue;
            }
            let (catch_type_idx, stack_cls_idx) = match handler.get_catch_type() {
                Some(cls) => {
                    let cidx = cp.add_class(cls);
                    (cidx, cidx)
                }
                None => (0, throwable_cls_idx),
            };
            let handler_pc = if let Some(&direct_pc) = direct_handler_pcs.get(&h_bid) {
                direct_pc
            } else if let Some(&cached_pc) = stub_cache.get(&(h_bid, catch_type_idx)) {
                if let Some(&ti) = bid_to_idx.get(&t_bid) {
                    stub_try_indices
                        .entry((h_bid, catch_type_idx))
                        .or_default()
                        .push(ti);
                }
                cached_pc
            } else {
                let stub_pc = w.code.len();
                w.adjust_stack(1);
                if let Some(Some(loc_id)) = block_catch_locals.get(&h_bid) {
                    if let Some((slot, ty)) = local_slots.get(loc_id) {
                        w.emit_store_local(*slot, ty);
                    } else {
                        w.emit_u8(0x57, -1);
                    }
                } else {
                    w.emit_u8(0x57, -1);
                }
                w.emit_goto(h_bid);
                stub_handler_frames.push((stub_pc, stack_cls_idx));
                stub_cache.insert((h_bid, catch_type_idx), stub_pc as u16);
                if let Some(&ti) = bid_to_idx.get(&t_bid) {
                    stub_try_indices
                        .entry((h_bid, catch_type_idx))
                        .or_default()
                        .push(ti);
                }
                stub_pc as u16
            };
            exception_table.push((try_start as u16, try_end as u16, handler_pc, catch_type_idx));
        }
        for ((h_bid, catch_type_idx), stub_pc_u16) in &stub_cache {
            let mut active: Option<HashSet<u32>> = None;
            if let Some(tries) = stub_try_indices.get(&(*h_bid, *catch_type_idx)) {
                for &ti in tries {
                    if let Some(ref din) = def_in[ti] {
                        match &mut active {
                            None => active = Some(din.clone()),
                            Some(acc) => acc.retain(|v| din.contains(v)),
                        }
                    }
                }
            }
            let h_idx = bid_to_idx.get(h_bid).copied();
            let hc = h_idx.and_then(|hi| blocks[hi].get_exception_catch_local().map(|l| l.0));
            let stub_active: HashSet<u32> = active
                .unwrap_or_else(|| fallback_active.clone())
                .into_iter()
                .filter(|v| {
                    param_id_set.contains(v)
                        || (Some(*v) != hc && h_idx.is_some_and(|hi| live_in[hi].contains(v)))
                })
                .collect();
            pc_frame_locals.insert(
                *stub_pc_u16 as usize,
                Self::build_frame_locals(&slot_vtypes, &param_id_set, &stub_active),
            );
        }
        Self::coalesce_exception_table(&mut exception_table);

        if w.code.len() >= 65535 {
            return Err(JvmError::Emit(format!(
                "method {} bytecode length {} exceeds 64KB JVM limit",
                method.get_name(),
                w.code.len()
            )));
        }

        let mut frame_pcs = w.patch_all()?;
        for pc in after_unconditional_pcs {
            frame_pcs.entry(pc).or_insert(None);
        }
        for (pc, stack_cls_idx) in direct_handler_frames {
            frame_pcs.insert(pc, Some(stack_cls_idx));
        }
        for (stub_pc, stack_cls_idx) in stub_handler_frames {
            frame_pcs.insert(stub_pc, Some(stack_cls_idx));
        }
        for (pc, vts) in w.synth_label_locals {
            pc_frame_locals.entry(pc).or_insert(vts);
        }

        let smt_bytes = if frame_pcs.is_empty() {
            None
        } else {
            let per_pc_frames: BTreeMap<usize, (Vec<VerificationType>, Option<u16>)> = frame_pcs
                .into_iter()
                .map(|(pc, stack_cls)| {
                    let locals = pc_frame_locals
                        .get(&pc)
                        .cloned()
                        .unwrap_or_else(|| fallback_vtypes.clone());
                    (pc, (locals, stack_cls))
                })
                .collect();
            Some(Self::build_stack_map_table(&per_pc_frames, &initial_vtypes))
        };

        Ok(Self::wrap_method_blob(
            effective_flags,
            name_idx,
            desc_idx,
            code_attr_idx,
            w.max_stack.saturating_add(4),
            max_locals,
            &w.code,
            &exception_table,
            smt_bytes.as_deref().map(|b| (smt_attr_idx, b)),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_stmt(
        stmt: &JirStmt,
        slots: &HashMap<u32, (u16, JavaType)>,
        slot_vtypes: &[(u16, u16, VerificationType, u32)],
        param_id_set: &HashSet<u32>,
        cur_def: &mut HashSet<u32>,
        field_map: &ClassFieldMap,
        super_map: &ClassSuperMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
    ) -> JvmResult<()> {
        match stmt {
            JirStmt::Assign { dst, expr } => {
                let (slot, dst_ty) = &slots[&dst.0];
                if *dst_ty == JavaType::Int
                    && *slot <= 255
                    && let Some(delta) = Self::match_iinc(dst.0, expr)
                {
                    w.code.push(0x84);
                    w.code.push(*slot as u8);
                    w.code.push(delta as u8);
                    return Ok(());
                }
                if let JirExpr::Select {
                    lhs,
                    rhs,
                    cmp,
                    true_val,
                    false_val,
                    ..
                } = expr
                {
                    let true_lbl = w.alloc_label();
                    let join_lbl = w.alloc_label();
                    Self::emit_cond_jump(
                        lhs, rhs, *cmp, false, true_lbl, slots, super_map, w, cp, bsms,
                    )?;
                    Self::emit_expr(false_val, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed_with_supers(
                        &false_val.get_type(),
                        dst_ty,
                        super_map,
                        w,
                        cp,
                    );
                    w.emit_store_local(*slot, dst_ty);
                    w.emit_goto(join_lbl);
                    w.bind_synth_label(true_lbl);
                    Self::emit_expr(true_val, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed_with_supers(
                        &true_val.get_type(),
                        dst_ty,
                        super_map,
                        w,
                        cp,
                    );
                    w.emit_store_local(*slot, dst_ty);
                    cur_def.insert(dst.0);
                    w.cur_frame_locals =
                        Self::build_frame_locals(slot_vtypes, param_id_set, cur_def);
                    w.bind_synth_label(join_lbl);
                    return Ok(());
                }
                Self::emit_expr(expr, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed_with_supers(&expr.get_type(), dst_ty, super_map, w, cp);
                w.emit_store_local(*slot, dst_ty);
            }
            JirStmt::StoreStatic {
                owner,
                name,
                desc,
                value,
            } => {
                Self::emit_expr(value, slots, super_map, w, cp, bsms)?;
                let target_ty = JavaType::from_descriptor(desc);
                Self::emit_coerce_if_needed_with_supers(
                    &value.get_type(),
                    &target_ty,
                    super_map,
                    w,
                    cp,
                );
                let fref = cp.add_fieldref(owner, name, desc);
                let delta = -(target_ty.get_slot_size() as i32);
                w.emit_u8_u16(0xb3, fref, delta);
            }
            JirStmt::StoreField {
                object,
                owner,
                name,
                desc,
                value,
            } => {
                if owner.starts_with('[') {
                    return Ok(());
                }
                Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                Self::emit_receiver_cast_if_needed(&object.get_type(), owner, super_map, w, cp);
                Self::emit_expr(value, slots, super_map, w, cp, bsms)?;
                let target_ty = JavaType::from_descriptor(desc);
                Self::emit_coerce_if_needed_with_supers(
                    &value.get_type(),
                    &target_ty,
                    super_map,
                    w,
                    cp,
                );
                let fref = cp.add_fieldref(owner, name, desc);
                let delta = -(1 + target_ty.get_slot_size() as i32);
                w.emit_u8_u16(0xb5, fref, delta);
            }
            JirStmt::StoreArray {
                array,
                index,
                elem_type,
                value,
            } => {
                Self::emit_expr(array, slots, super_map, w, cp, bsms)?;
                Self::emit_array_cast_if_needed(&array.get_type(), elem_type, w, cp);
                Self::emit_expr(index, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed(&index.get_type(), &JavaType::Int, w, cp);
                Self::emit_expr(value, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed_with_supers(
                    &value.get_type(),
                    elem_type,
                    super_map,
                    w,
                    cp,
                );
                let (op, delta) = match elem_type {
                    JavaType::Boolean | JavaType::Byte => (0x54, -3),
                    JavaType::Char => (0x55, -3),
                    JavaType::Short => (0x56, -3),
                    JavaType::Int => (0x4f, -3),
                    JavaType::Long => (0x50, -4),
                    JavaType::Float => (0x51, -3),
                    JavaType::Double => (0x52, -4),
                    _ => (0x53, -3),
                };
                w.emit_u8(op, delta);
            }
            JirStmt::Invoke {
                dst,
                kind,
                owner,
                name,
                desc,
                args,
                return_type,
            } => {
                let is_init_call = *kind == InvokeKind::Special && name == "<init>";
                let call_kind = if is_init_call && field_map.contains_key(owner) {
                    InvokeKind::Virtual
                } else {
                    *kind
                };
                let call_name = if is_init_call && field_map.contains_key(owner) {
                    "__g2b_init"
                } else {
                    name.as_str()
                };
                if is_init_call && !field_map.contains_key(owner) {
                    if let Some(d) = dst {
                        let (slot, dst_ty) = &slots[&d.0];
                        Self::emit_default_value(dst_ty, w);
                        w.emit_store_local(*slot, dst_ty);
                    }
                    return Ok(());
                }

                let (expected_params, actual_ret) = Self::parse_descriptor(desc);
                let is_static = call_kind.is_static();
                let mut popped_slots: i32 = 0;

                if !is_static {
                    if let Some(recv) = args.first() {
                        Self::emit_expr(recv, slots, super_map, w, cp, bsms)?;
                        Self::emit_receiver_cast_if_needed(
                            &recv.get_type(),
                            owner,
                            super_map,
                            w,
                            cp,
                        );
                    } else {
                        w.emit_u8(0x01, 1);
                    }
                    popped_slots += 1;
                }

                let arg_offset = usize::from(!is_static);
                for (pi, expected_ty) in expected_params.iter().enumerate() {
                    if let Some(arg) = args.get(pi + arg_offset) {
                        Self::emit_expr(arg, slots, super_map, w, cp, bsms)?;
                        Self::emit_coerce_if_needed_with_supers(
                            &arg.get_type(),
                            expected_ty,
                            super_map,
                            w,
                            cp,
                        );
                    } else {
                        Self::emit_default_value(expected_ty, w);
                    }
                    popped_slots += expected_ty.get_slot_size() as i32;
                }

                let eff_ret = if actual_ret != JavaType::Unknown {
                    &actual_ret
                } else {
                    return_type
                };
                let pushed_slots = if *eff_ret == JavaType::Void {
                    0
                } else {
                    eff_ret.get_slot_size() as i32
                };
                let delta = pushed_slots - popped_slots;
                match call_kind {
                    InvokeKind::Static => {
                        let mref = cp.add_methodref(owner, call_name, desc);
                        w.emit_u8_u16(0xb8, mref, delta);
                    }
                    InvokeKind::StaticInterface => {
                        let iref = cp.add_interface_methodref(owner, call_name, desc);
                        w.emit_u8_u16(0xb8, iref, delta);
                    }
                    InvokeKind::Virtual => {
                        let mref = cp.add_methodref(owner, call_name, desc);
                        w.emit_u8_u16(0xb6, mref, delta);
                    }
                    InvokeKind::Special => {
                        let mref = cp.add_methodref(owner, call_name, desc);
                        w.emit_u8_u16(0xb7, mref, delta);
                    }
                    InvokeKind::Interface => {
                        let iref = cp.add_interface_methodref(owner, call_name, desc);
                        w.code.push(0xb9);
                        w.code.extend_from_slice(&iref.to_be_bytes());
                        w.code.push(popped_slots as u8);
                        w.code.push(0);
                        w.adjust_stack(delta);
                    }
                }
                if let Some(d) = dst {
                    let (slot, dst_ty) = &slots[&d.0];
                    if *eff_ret == JavaType::Void {
                        Self::emit_default_value(dst_ty, w);
                    } else {
                        Self::emit_coerce_if_needed_with_supers(eff_ret, dst_ty, super_map, w, cp);
                    }
                    w.emit_store_local(*slot, dst_ty);
                } else if *eff_ret != JavaType::Void {
                    if eff_ret.is_wide() {
                        w.emit_u8(0x58, -2);
                    } else {
                        w.emit_u8(0x57, -1);
                    }
                }
            }
            JirStmt::StringConcat { dst, recipe, args } => {
                let sb_cls = cp.add_class("java/lang/StringBuilder");
                let sb_init = cp.add_methodref("java/lang/StringBuilder", "<init>", "()V");
                let sb_to_str = cp.add_methodref(
                    "java/lang/StringBuilder",
                    "toString",
                    "()Ljava/lang/String;",
                );
                w.emit_u8_u16(0xbb, sb_cls, 1);
                w.emit_u8(0x59, 1);
                w.emit_u8_u16(0xb7, sb_init, -1);

                for (ch, arg) in recipe.chars().zip(args.iter()) {
                    Self::emit_expr(arg, slots, super_map, w, cp, bsms)?;
                    let (app_desc, arg_slots, target_ty) = match ch {
                        'I' => ("(I)Ljava/lang/StringBuilder;", 1, Some(JavaType::Int)),
                        'J' => ("(J)Ljava/lang/StringBuilder;", 2, Some(JavaType::Long)),
                        'Z' => ("(Z)Ljava/lang/StringBuilder;", 1, Some(JavaType::Boolean)),
                        'C' => ("(C)Ljava/lang/StringBuilder;", 1, Some(JavaType::Char)),
                        'F' => ("(F)Ljava/lang/StringBuilder;", 1, Some(JavaType::Float)),
                        'D' => ("(D)Ljava/lang/StringBuilder;", 2, Some(JavaType::Double)),
                        'A' => {
                            if arg.get_type() == JavaType::Object("java/lang/String".to_string()) {
                                ("(Ljava/lang/String;)Ljava/lang/StringBuilder;", 1, None)
                            } else {
                                (
                                    "(Ljava/lang/Object;)Ljava/lang/StringBuilder;",
                                    1,
                                    Some(JavaType::Object("java/lang/Object".to_string())),
                                )
                            }
                        }
                        _ => (
                            "(Ljava/lang/Object;)Ljava/lang/StringBuilder;",
                            1,
                            Some(JavaType::Object("java/lang/Object".to_string())),
                        ),
                    };
                    if let Some(tty) = target_ty {
                        Self::emit_coerce_if_needed_with_supers(
                            &arg.get_type(),
                            &tty,
                            super_map,
                            w,
                            cp,
                        );
                    }
                    let app_ref = cp.add_methodref("java/lang/StringBuilder", "append", app_desc);
                    w.emit_u8_u16(0xb6, app_ref, -arg_slots);
                }

                w.emit_u8_u16(0xb6, sb_to_str, 0);
                let (slot, dst_ty) = &slots[&dst.0];
                Self::emit_coerce_if_needed_with_supers(
                    &JavaType::Object("java/lang/String".to_string()),
                    dst_ty,
                    super_map,
                    w,
                    cp,
                );
                w.emit_store_local(*slot, dst_ty);
            }
            JirStmt::NewInstance {
                dst,
                class_name,
                desc,
                args,
            } => {
                let cidx = cp.add_class(class_name);
                w.emit_u8_u16(0xbb, cidx, 1);
                w.emit_u8(0x59, 1);
                let (expected_params, _) = Self::parse_descriptor(desc);
                let mut popped_slots: i32 = 1;
                for (pi, expected_ty) in expected_params.iter().enumerate() {
                    if let Some(arg) = args.get(pi) {
                        Self::emit_expr(arg, slots, super_map, w, cp, bsms)?;
                        Self::emit_coerce_if_needed_with_supers(
                            &arg.get_type(),
                            expected_ty,
                            super_map,
                            w,
                            cp,
                        );
                    } else {
                        Self::emit_default_value(expected_ty, w);
                    }
                    popped_slots += expected_ty.get_slot_size() as i32;
                }
                let init_ref = cp.add_methodref(class_name, "<init>", desc);
                w.emit_u8_u16(0xb7, init_ref, -popped_slots);
                if let Some(d) = dst {
                    let (slot, dst_ty) = &slots[&d.0];
                    Self::emit_coerce_if_needed_with_supers(
                        &JavaType::Object(class_name.clone()),
                        dst_ty,
                        super_map,
                        w,
                        cp,
                    );
                    w.emit_store_local(*slot, dst_ty);
                } else {
                    w.emit_u8(0x57, -1);
                }
            }
            JirStmt::DiagnosticStub { message } => {
                let ex_cls = cp.add_class("java/lang/UnsupportedOperationException");
                let ex_init = cp.add_methodref(
                    "java/lang/UnsupportedOperationException",
                    "<init>",
                    "(Ljava/lang/String;)V",
                );
                let msg_idx = cp.add_string(message);
                w.emit_u8_u16(0xbb, ex_cls, 1);
                w.emit_u8(0x59, 1);
                w.emit_ldc(msg_idx, 1);
                w.emit_u8_u16(0xb7, ex_init, -2);
                w.emit_u8(0xbf, -1);
            }
        }
        Ok(())
    }

    fn emit_expr(
        expr: &JirExpr,
        slots: &HashMap<u32, (u16, JavaType)>,
        super_map: &ClassSuperMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
    ) -> JvmResult<()> {
        match expr {
            JirExpr::Local(id, expr_ty) => {
                let (slot, slot_ty) = &slots[&id.0];
                w.emit_load_local(*slot, slot_ty);
                Self::emit_coerce_if_needed_with_supers(slot_ty, expr_ty, super_map, w, cp);
            }
            JirExpr::ConstInt(v) => w.emit_push_int(*v, cp),
            JirExpr::ConstLong(v) => w.emit_push_long(*v, cp),
            JirExpr::ConstFloat(v) => w.emit_push_float(*v, cp),
            JirExpr::ConstDouble(v) => w.emit_push_double(*v, cp),
            JirExpr::ConstNull => w.emit_u8(0x01, 1),
            JirExpr::ConstString(s) => {
                let idx = cp.add_string(s);
                w.emit_ldc(idx, 1);
            }
            JirExpr::ConstClass(cls) => {
                let idx = cp.add_class(cls);
                w.emit_ldc(idx, 1);
            }
            JirExpr::LoadStatic {
                owner,
                name,
                desc,
                java_type,
            } => {
                let actual_ty = JavaType::from_descriptor(desc);
                let fref = cp.add_fieldref(owner, name, desc);
                w.emit_u8_u16(0xb2, fref, actual_ty.get_slot_size() as i32);
                Self::emit_coerce_if_needed_with_supers(&actual_ty, java_type, super_map, w, cp);
            }
            JirExpr::LoadField {
                object,
                owner,
                name,
                desc,
                java_type,
            } => {
                if owner == "java/lang/Integer" && name == "__intValue" {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(
                        &object.get_type(),
                        "java/lang/Integer",
                        super_map,
                        w,
                        cp,
                    );
                    let mref = cp.add_methodref("java/lang/Integer", "intValue", "()I");
                    w.emit_u8_u16(0xb6, mref, 0);
                } else if owner == "java/lang/Long" && name == "__longValue" {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(
                        &object.get_type(),
                        "java/lang/Long",
                        super_map,
                        w,
                        cp,
                    );
                    let mref = cp.add_methodref("java/lang/Long", "longValue", "()J");
                    w.emit_u8_u16(0xb6, mref, 1);
                } else if owner == "java/lang/Double" && name == "__doubleValue" {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(
                        &object.get_type(),
                        "java/lang/Double",
                        super_map,
                        w,
                        cp,
                    );
                    let mref = cp.add_methodref("java/lang/Double", "doubleValue", "()D");
                    w.emit_u8_u16(0xb6, mref, 1);
                } else if owner == "java/lang/Float" && name == "__floatValue" {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(
                        &object.get_type(),
                        "java/lang/Float",
                        super_map,
                        w,
                        cp,
                    );
                    let mref = cp.add_methodref("java/lang/Float", "floatValue", "()F");
                    w.emit_u8_u16(0xb6, mref, 0);
                } else if owner == "java/util/ArrayList" && name == "__size" {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(
                        &object.get_type(),
                        "java/util/ArrayList",
                        super_map,
                        w,
                        cp,
                    );
                    let mref = cp.add_methodref("java/util/ArrayList", "size", "()I");
                    w.emit_u8_u16(0xb6, mref, 0);
                } else if owner == "java/util/HashMap" && name == "__size" {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(
                        &object.get_type(),
                        "java/util/HashMap",
                        super_map,
                        w,
                        cp,
                    );
                    let mref = cp.add_methodref("java/util/HashMap", "size", "()I");
                    w.emit_u8_u16(0xb6, mref, 0);
                } else if owner == "java/util/Iterator" && name == "__hasNext" {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(
                        &object.get_type(),
                        "java/util/Iterator",
                        super_map,
                        w,
                        cp,
                    );
                    let iref = cp.add_interface_methodref("java/util/Iterator", "hasNext", "()Z");
                    w.code.push(0xb9);
                    w.code.extend_from_slice(&iref.to_be_bytes());
                    w.code.push(1);
                    w.code.push(0);
                    w.adjust_stack(0);
                } else if owner.starts_with("java/util/concurrent/atomic/Atomic") && name == "__get"
                {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(&object.get_type(), owner, super_map, w, cp);
                    let mref = cp.add_methodref(owner, "get", desc);
                    let ret_slots = if desc == "()J" { 1 } else { 0 };
                    w.emit_u8_u16(0xb6, mref, ret_slots);
                } else if let Some(getter_name) = name.strip_prefix("__").filter(|g| {
                    matches!(
                        *g,
                        "getSource"
                            | "getRootPane"
                            | "getContentPane"
                            | "getParent"
                            | "getFont"
                            | "isVisible"
                    )
                }) {
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(&object.get_type(), owner, super_map, w, cp);
                    let mref = cp.add_methodref(owner, getter_name, desc);
                    w.emit_u8_u16(0xb6, mref, 0);
                } else if owner.starts_with('[') {
                    Self::emit_default_value(java_type, w);
                } else {
                    let actual_ty = JavaType::from_descriptor(desc);
                    Self::emit_expr(object, slots, super_map, w, cp, bsms)?;
                    Self::emit_receiver_cast_if_needed(&object.get_type(), owner, super_map, w, cp);
                    let fref = cp.add_fieldref(owner, name, desc);
                    w.emit_u8_u16(0xb4, fref, actual_ty.get_slot_size() as i32 - 1);
                    Self::emit_coerce_if_needed_with_supers(
                        &actual_ty, java_type, super_map, w, cp,
                    );
                }
            }
            JirExpr::ArrayLength(arr) => {
                Self::emit_expr(arr, slots, super_map, w, cp, bsms)?;
                if !arr.get_type().is_reference() {
                    Self::emit_coerce_if_needed(
                        &arr.get_type(),
                        &JavaType::Object("java/lang/Object".to_string()),
                        w,
                        cp,
                    );
                }
                if !matches!(arr.get_type(), JavaType::Array(_)) {
                    let cidx = cp.add_class("[Ljava/lang/Object;");
                    w.emit_u8_u16(0xc0, cidx, 0);
                }
                w.emit_u8(0xbe, 0);
            }
            JirExpr::LoadArray {
                array,
                index,
                elem_type,
            } => {
                if array.get_type() == JavaType::Object("java/util/ArrayList".to_string()) {
                    Self::emit_expr(array, slots, super_map, w, cp, bsms)?;
                    Self::emit_expr(index, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&index.get_type(), &JavaType::Int, w, cp);
                    let mref =
                        cp.add_methodref("java/util/ArrayList", "get", "(I)Ljava/lang/Object;");
                    w.emit_u8_u16(0xb6, mref, -1);
                } else {
                    Self::emit_expr(array, slots, super_map, w, cp, bsms)?;
                    Self::emit_array_cast_if_needed(&array.get_type(), elem_type, w, cp);
                    Self::emit_expr(index, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&index.get_type(), &JavaType::Int, w, cp);
                    let (op, delta) = match elem_type {
                        JavaType::Boolean | JavaType::Byte => (0x33, -1),
                        JavaType::Char => (0x34, -1),
                        JavaType::Short => (0x35, -1),
                        JavaType::Int => (0x2e, -1),
                        JavaType::Long => (0x2f, 0),
                        JavaType::Float => (0x30, -1),
                        JavaType::Double => (0x31, 0),
                        _ => (0x32, -1),
                    };
                    w.emit_u8(op, delta);
                }
            }
            JirExpr::LoadUtf16CharLE {
                byte_array,
                byte_index,
            } => {
                Self::emit_expr(byte_array, slots, super_map, w, cp, bsms)?;
                Self::emit_array_cast_if_needed(&byte_array.get_type(), &JavaType::Byte, w, cp);
                Self::emit_expr(byte_index, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed(&byte_index.get_type(), &JavaType::Int, w, cp);
                let mref = cp.add_methodref(BRIDGE_CLASS_NAME, "getCharLE", "([BI)I");
                w.emit_u8_u16(0xb8, mref, -1);
            }
            JirExpr::StringUtf16Bytes(s) => {
                Self::emit_expr(s, slots, super_map, w, cp, bsms)?;
                Self::emit_receiver_cast_if_needed(
                    &s.get_type(),
                    "java/lang/String",
                    super_map,
                    w,
                    cp,
                );
                let mref =
                    cp.add_methodref(BRIDGE_CLASS_NAME, "stringBytes", "(Ljava/lang/String;)[B");
                w.emit_u8_u16(0xb8, mref, 0);
            }
            JirExpr::NewObject(cls) => match cls.as_str() {
                "java/lang/Integer" => {
                    w.emit_u8(0x03, 1);
                    let m =
                        cp.add_methodref("java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;");
                    w.emit_u8_u16(0xb8, m, 0);
                }
                "java/lang/Long" => {
                    w.emit_u8(0x09, 2);
                    let m = cp.add_methodref("java/lang/Long", "valueOf", "(J)Ljava/lang/Long;");
                    w.emit_u8_u16(0xb8, m, -1);
                }
                "java/lang/Double" => {
                    w.emit_u8(0x0e, 2);
                    let m =
                        cp.add_methodref("java/lang/Double", "valueOf", "(D)Ljava/lang/Double;");
                    w.emit_u8_u16(0xb8, m, -1);
                }
                "java/lang/Float" => {
                    w.emit_u8(0x0b, 1);
                    let m = cp.add_methodref("java/lang/Float", "valueOf", "(F)Ljava/lang/Float;");
                    w.emit_u8_u16(0xb8, m, 0);
                }
                "java/lang/Boolean" => {
                    w.emit_u8(0x03, 1);
                    let m =
                        cp.add_methodref("java/lang/Boolean", "valueOf", "(Z)Ljava/lang/Boolean;");
                    w.emit_u8_u16(0xb8, m, 0);
                }
                "java/lang/Character" => {
                    w.emit_u8(0x03, 1);
                    let m = cp.add_methodref(
                        "java/lang/Character",
                        "valueOf",
                        "(C)Ljava/lang/Character;",
                    );
                    w.emit_u8_u16(0xb8, m, 0);
                }
                "java/lang/Byte" => {
                    w.emit_u8(0x03, 1);
                    let m = cp.add_methodref("java/lang/Byte", "valueOf", "(B)Ljava/lang/Byte;");
                    w.emit_u8_u16(0xb8, m, 0);
                }
                "java/lang/Short" => {
                    w.emit_u8(0x03, 1);
                    let m = cp.add_methodref("java/lang/Short", "valueOf", "(S)Ljava/lang/Short;");
                    w.emit_u8_u16(0xb8, m, 0);
                }
                "java/util/Iterator" => {
                    let m = cp.add_methodref(
                        "java/util/Collections",
                        "emptyIterator",
                        "()Ljava/util/Iterator;",
                    );
                    w.emit_u8_u16(0xb8, m, 1);
                }
                _ => {
                    let cidx = cp.add_class(cls);
                    let init_ref = cp.add_methodref(cls, "<init>", "()V");
                    w.emit_u8_u16(0xbb, cidx, 1);
                    w.emit_u8(0x59, 1);
                    w.emit_u8_u16(0xb7, init_ref, -1);
                }
            },
            JirExpr::NewArray { elem_type, length } => {
                Self::emit_expr(length, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed(&length.get_type(), &JavaType::Int, w, cp);
                match elem_type {
                    JavaType::Boolean => w.emit_u8_u8(0xbc, 4, 0),
                    JavaType::Char => w.emit_u8_u8(0xbc, 5, 0),
                    JavaType::Float => w.emit_u8_u8(0xbc, 6, 0),
                    JavaType::Double => w.emit_u8_u8(0xbc, 7, 0),
                    JavaType::Byte => w.emit_u8_u8(0xbc, 8, 0),
                    JavaType::Short => w.emit_u8_u8(0xbc, 9, 0),
                    JavaType::Int => w.emit_u8_u8(0xbc, 10, 0),
                    JavaType::Long => w.emit_u8_u8(0xbc, 11, 0),
                    _ => {
                        let cidx = cp.add_class(&elem_type.get_internal_name());
                        w.emit_u8_u16(0xbd, cidx, 0);
                    }
                }
            }
            JirExpr::InstanceOf { expr, class_name } => {
                Self::emit_expr(expr, slots, super_map, w, cp, bsms)?;
                if !expr.get_type().is_reference() {
                    Self::emit_coerce_if_needed(
                        &expr.get_type(),
                        &JavaType::Object("java/lang/Object".to_string()),
                        w,
                        cp,
                    );
                }
                let cidx = cp.add_class(class_name);
                w.emit_u8_u16(0xc1, cidx, 0);
            }
            JirExpr::CheckCast {
                expr,
                class_name,
                java_type,
            } => {
                Self::emit_expr(expr, slots, super_map, w, cp, bsms)?;
                let expr_ty = expr.get_type();
                if !expr_ty.is_reference() {
                    Self::emit_coerce_if_needed(
                        &expr_ty,
                        &JavaType::Object("java/lang/Object".to_string()),
                        w,
                        cp,
                    );
                }
                let redundant_first = matches!(&expr_ty, JavaType::Object(sub)
                    if sub == class_name || Self::is_subclass_of(sub, class_name, super_map))
                    || (matches!(&expr_ty, JavaType::Array(_))
                        && expr_ty.get_internal_name() == *class_name);
                if !redundant_first && class_name != "java/lang/Object" {
                    let cidx = cp.add_class(class_name);
                    w.emit_u8_u16(0xc0, cidx, 0);
                }
                if java_type.is_reference() {
                    let target = java_type.get_internal_name();
                    let redundant_second = target == *class_name
                        || target == "java/lang/Object"
                        || Self::is_subclass_of(class_name, &target, super_map)
                        || matches!(&expr_ty, JavaType::Object(sub)
                            if sub == &target || Self::is_subclass_of(sub, &target, super_map));
                    if !redundant_second {
                        let tidx = cp.add_class(&target);
                        w.emit_u8_u16(0xc0, tidx, 0);
                    }
                }
            }
            JirExpr::Unary {
                op,
                operand,
                java_type,
            } => {
                Self::emit_expr(operand, slots, super_map, w, cp, bsms)?;
                let op_ty = operand.get_type();
                let is_long = *java_type == JavaType::Long;
                match op {
                    UnaryOp::Neg => {
                        Self::emit_coerce_if_needed(&op_ty, java_type, w, cp);
                        let opcode = match java_type {
                            JavaType::Long => 0x75,
                            JavaType::Float => 0x76,
                            JavaType::Double => 0x77,
                            _ => 0x74,
                        };
                        w.emit_u8(opcode, 0);
                    }
                    UnaryOp::BitNot => {
                        if is_long {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                            w.emit_push_long(-1, cp);
                            w.emit_u8(0x83, -2);
                        } else {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                            w.emit_u8(0x02, 1);
                            w.emit_u8(0x82, -1);
                        }
                    }
                    UnaryOp::I2L => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                    }
                    UnaryOp::U32ToL => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                        w.emit_push_long(0xffff_ffff, cp);
                        w.emit_u8(0x7f, -2);
                    }
                    UnaryOp::L2I => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                    }
                    UnaryOp::I2B => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                        w.emit_u8(0x91, 0);
                    }
                    UnaryOp::I2S => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                        w.emit_u8(0x93, 0);
                    }
                    UnaryOp::I2C => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                        w.emit_u8(0x92, 0);
                    }
                    UnaryOp::I2F => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                        w.emit_u8(0x86, 0);
                    }
                    UnaryOp::I2D => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                        w.emit_u8(0x87, 1);
                    }
                    UnaryOp::L2F => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                        w.emit_u8(0x89, -1);
                    }
                    UnaryOp::L2D => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                        w.emit_u8(0x8a, 0);
                    }
                    UnaryOp::F2I => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Float, w, cp);
                        w.emit_u8(0x8b, 0);
                    }
                    UnaryOp::F2L => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Float, w, cp);
                        w.emit_u8(0x8c, 1);
                    }
                    UnaryOp::F2D => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Float, w, cp);
                        w.emit_u8(0x8d, 1);
                    }
                    UnaryOp::D2I => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        w.emit_u8(0x8e, -1);
                    }
                    UnaryOp::D2L => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        w.emit_u8(0x8f, 0);
                    }
                    UnaryOp::D2F => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        w.emit_u8(0x90, -1);
                    }
                    UnaryOp::DoubleToRawLongBits => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        let m = cp.add_methodref("java/lang/Double", "doubleToRawLongBits", "(D)J");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::LongBitsToDouble => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                        let m = cp.add_methodref("java/lang/Double", "longBitsToDouble", "(J)D");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::FloatToRawIntBits => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Float, w, cp);
                        let m = cp.add_methodref("java/lang/Float", "floatToRawIntBits", "(F)I");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::IntBitsToFloat => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                        let m = cp.add_methodref("java/lang/Float", "intBitsToFloat", "(I)F");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::Sqrt => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        let m = cp.add_methodref("java/lang/Math", "sqrt", "(D)D");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::Floor => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        let m = cp.add_methodref("java/lang/Math", "floor", "(D)D");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::Ceil => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        let m = cp.add_methodref("java/lang/Math", "ceil", "(D)D");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::Rint => {
                        Self::emit_coerce_if_needed(&op_ty, &JavaType::Double, w, cp);
                        let m = cp.add_methodref("java/lang/Math", "rint", "(D)D");
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                    UnaryOp::PopCnt => {
                        let m = if is_long {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                            cp.add_methodref("java/lang/Long", "bitCount", "(J)I")
                        } else {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                            cp.add_methodref("java/lang/Integer", "bitCount", "(I)I")
                        };
                        w.emit_u8_u16(0xb8, m, if is_long { -1 } else { 0 });
                        if is_long {
                            w.emit_u8(0x85, 1);
                        }
                    }
                    UnaryOp::LzCnt => {
                        let m = if is_long {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                            cp.add_methodref("java/lang/Long", "numberOfLeadingZeros", "(J)I")
                        } else {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                            cp.add_methodref("java/lang/Integer", "numberOfLeadingZeros", "(I)I")
                        };
                        w.emit_u8_u16(0xb8, m, if is_long { -1 } else { 0 });
                        if is_long {
                            w.emit_u8(0x85, 1);
                        }
                    }
                    UnaryOp::TzCnt => {
                        let m = if is_long {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                            cp.add_methodref("java/lang/Long", "numberOfTrailingZeros", "(J)I")
                        } else {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                            cp.add_methodref("java/lang/Integer", "numberOfTrailingZeros", "(I)I")
                        };
                        w.emit_u8_u16(0xb8, m, if is_long { -1 } else { 0 });
                        if is_long {
                            w.emit_u8(0x85, 1);
                        }
                    }
                    UnaryOp::Bswap => {
                        let m = if is_long {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Long, w, cp);
                            cp.add_methodref("java/lang/Long", "reverseBytes", "(J)J")
                        } else {
                            Self::emit_coerce_if_needed(&op_ty, &JavaType::Int, w, cp);
                            cp.add_methodref("java/lang/Integer", "reverseBytes", "(I)I")
                        };
                        w.emit_u8_u16(0xb8, m, 0);
                    }
                }
            }
            JirExpr::Binary {
                op,
                lhs,
                rhs,
                java_type,
            } => match java_type {
                JavaType::Double => {
                    Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&lhs.get_type(), &JavaType::Double, w, cp);
                    Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&rhs.get_type(), &JavaType::Double, w, cp);
                    let opcode = match op {
                        BinaryOp::Add => 0x63,
                        BinaryOp::Sub => 0x67,
                        BinaryOp::Mul => 0x6b,
                        BinaryOp::Div => 0x6f,
                        BinaryOp::Rem => 0x73,
                        _ => 0x63,
                    };
                    w.emit_u8(opcode, -2);
                }
                JavaType::Float => {
                    Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&lhs.get_type(), &JavaType::Float, w, cp);
                    Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&rhs.get_type(), &JavaType::Float, w, cp);
                    let opcode = match op {
                        BinaryOp::Add => 0x62,
                        BinaryOp::Sub => 0x66,
                        BinaryOp::Mul => 0x6a,
                        BinaryOp::Div => 0x6e,
                        BinaryOp::Rem => 0x72,
                        _ => 0x62,
                    };
                    w.emit_u8(opcode, -1);
                }
                JavaType::Long => {
                    Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&lhs.get_type(), &JavaType::Long, w, cp);
                    Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                    let is_shift = matches!(op, BinaryOp::Shl | BinaryOp::Shr | BinaryOp::UShr);
                    if is_shift {
                        Self::emit_coerce_if_needed(&rhs.get_type(), &JavaType::Int, w, cp);
                    } else {
                        Self::emit_coerce_if_needed(&rhs.get_type(), &JavaType::Long, w, cp);
                    }
                    let (opcode, delta) = match op {
                        BinaryOp::Add => (0x61, -2),
                        BinaryOp::Sub => (0x65, -2),
                        BinaryOp::Mul => (0x69, -2),
                        BinaryOp::Div => (0x6d, -2),
                        BinaryOp::Rem => (0x71, -2),
                        BinaryOp::Shl => (0x79, -1),
                        BinaryOp::Shr => (0x7b, -1),
                        BinaryOp::UShr => (0x7d, -1),
                        BinaryOp::And => (0x7f, -2),
                        BinaryOp::Or => (0x81, -2),
                        BinaryOp::Xor => (0x83, -2),
                    };
                    w.emit_u8(opcode, delta);
                }
                _ => {
                    Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&lhs.get_type(), &JavaType::Int, w, cp);
                    Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed(&rhs.get_type(), &JavaType::Int, w, cp);
                    let opcode = match op {
                        BinaryOp::Add => 0x60,
                        BinaryOp::Sub => 0x64,
                        BinaryOp::Mul => 0x68,
                        BinaryOp::Div => 0x6c,
                        BinaryOp::Rem => 0x70,
                        BinaryOp::Shl => 0x78,
                        BinaryOp::Shr => 0x7a,
                        BinaryOp::UShr => 0x7c,
                        BinaryOp::And => 0x7e,
                        BinaryOp::Or => 0x80,
                        BinaryOp::Xor => 0x82,
                    };
                    w.emit_u8(opcode, -1);
                }
            },
            JirExpr::Select { .. } => {
                return Err(JvmError::Emit(
                    "nested Select expression outside top-level assignment is unsupported".into(),
                ));
            }
            JirExpr::InvokeDynamicLambda {
                info,
                captured_args,
            } => {
                let mut popped = 0i32;
                for (arg, cap_ty) in captured_args.iter().zip(info.get_captured_types().iter()) {
                    Self::emit_expr(arg, slots, super_map, w, cp, bsms)?;
                    Self::emit_coerce_if_needed_with_supers(
                        &arg.get_type(),
                        cap_ty,
                        super_map,
                        w,
                        cp,
                    );
                    popped += cap_ty.get_slot_size() as i32;
                }
                let indy_idx = Self::register_lambda_indy(info, cp, bsms);
                w.code.push(0xba);
                w.code.extend_from_slice(&indy_idx.to_be_bytes());
                w.code.push(0);
                w.code.push(0);
                w.adjust_stack(1 - popped);
            }
            JirExpr::Invoke {
                kind,
                owner,
                name,
                desc,
                args,
                return_type,
            } => {
                let (expected_params, actual_ret) = Self::parse_descriptor(desc);
                let is_static = kind.is_static();
                let mut popped_slots: i32 = 0;

                if !is_static {
                    if let Some(recv) = args.first() {
                        Self::emit_expr(recv, slots, super_map, w, cp, bsms)?;
                        Self::emit_receiver_cast_if_needed(
                            &recv.get_type(),
                            owner,
                            super_map,
                            w,
                            cp,
                        );
                    } else {
                        w.emit_u8(0x01, 1);
                    }
                    popped_slots += 1;
                }

                let arg_offset = usize::from(!is_static);
                for (pi, expected_ty) in expected_params.iter().enumerate() {
                    if let Some(arg) = args.get(pi + arg_offset) {
                        Self::emit_expr(arg, slots, super_map, w, cp, bsms)?;
                        Self::emit_coerce_if_needed_with_supers(
                            &arg.get_type(),
                            expected_ty,
                            super_map,
                            w,
                            cp,
                        );
                    } else {
                        Self::emit_default_value(expected_ty, w);
                    }
                    popped_slots += expected_ty.get_slot_size() as i32;
                }

                let eff_ret = if actual_ret != JavaType::Unknown {
                    &actual_ret
                } else {
                    return_type
                };
                let pushed_slots = if *eff_ret == JavaType::Void {
                    0
                } else {
                    eff_ret.get_slot_size() as i32
                };
                let delta = pushed_slots - popped_slots;
                match kind {
                    InvokeKind::Static => {
                        let mref = cp.add_methodref(owner, name, desc);
                        w.emit_u8_u16(0xb8, mref, delta);
                    }
                    InvokeKind::StaticInterface => {
                        let iref = cp.add_interface_methodref(owner, name, desc);
                        w.emit_u8_u16(0xb8, iref, delta);
                    }
                    InvokeKind::Virtual => {
                        let mref = cp.add_methodref(owner, name, desc);
                        w.emit_u8_u16(0xb6, mref, delta);
                    }
                    InvokeKind::Special => {
                        let mref = cp.add_methodref(owner, name, desc);
                        w.emit_u8_u16(0xb7, mref, delta);
                    }
                    InvokeKind::Interface => {
                        let iref = cp.add_interface_methodref(owner, name, desc);
                        w.code.push(0xb9);
                        w.code.extend_from_slice(&iref.to_be_bytes());
                        w.code.push(popped_slots as u8);
                        w.code.push(0);
                        w.adjust_stack(delta);
                    }
                }
                if *eff_ret == JavaType::Void {
                    Self::emit_default_value(return_type, w);
                } else {
                    Self::emit_coerce_if_needed_with_supers(eff_ret, return_type, super_map, w, cp);
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_terminator(
        term: &JirTerminator,
        next_block: Option<u32>,
        method_ret_ty: &JavaType,
        slots: &HashMap<u32, (u16, JavaType)>,
        super_map: &ClassSuperMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
    ) -> JvmResult<()> {
        match term {
            JirTerminator::Goto(target) => {
                if next_block != Some(target.0) {
                    w.emit_goto(target.0);
                }
            }
            JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } => {
                if next_block == Some(true_target.0) {
                    Self::emit_cond_jump(
                        lhs,
                        rhs,
                        *cmp,
                        true,
                        false_target.0,
                        slots,
                        super_map,
                        w,
                        cp,
                        bsms,
                    )?;
                } else {
                    Self::emit_cond_jump(
                        lhs,
                        rhs,
                        *cmp,
                        false,
                        true_target.0,
                        slots,
                        super_map,
                        w,
                        cp,
                        bsms,
                    )?;
                    if next_block != Some(false_target.0) {
                        w.emit_goto(false_target.0);
                    }
                }
            }
            JirTerminator::TableSwitch {
                index,
                low,
                high,
                targets,
                default_target,
            } => {
                Self::emit_expr(index, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed(&index.get_type(), &JavaType::Int, w, cp);
                let target_labels: Vec<u32> = targets.iter().map(|b| b.0).collect();
                w.emit_tableswitch(*low, *high, &target_labels, default_target.0);
            }
            JirTerminator::LookupSwitch {
                key,
                cases,
                default_target,
            } => {
                Self::emit_expr(key, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed(&key.get_type(), &JavaType::Int, w, cp);
                let mut sorted: Vec<(i32, u32)> = cases.iter().map(|(k, b)| (*k, b.0)).collect();
                sorted.sort_by_key(|(k, _)| *k);
                w.emit_lookupswitch(&sorted, default_target.0);
            }
            JirTerminator::Return(None) => w.emit_u8(0xb1, 0),
            JirTerminator::Return(Some(expr)) => {
                if *method_ret_ty == JavaType::Void {
                    w.emit_u8(0xb1, 0);
                    return Ok(());
                }
                Self::emit_expr(expr, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed_with_supers(
                    &expr.get_type(),
                    method_ret_ty,
                    super_map,
                    w,
                    cp,
                );
                match method_ret_ty {
                    JavaType::Long => w.emit_u8(0xad, -2),
                    JavaType::Float => w.emit_u8(0xae, -1),
                    JavaType::Double => w.emit_u8(0xaf, -2),
                    t if t.is_reference() => w.emit_u8(0xb0, -1),
                    _ => w.emit_u8(0xac, -1),
                }
            }
            JirTerminator::ThrowNew {
                exception_class,
                message,
            } => {
                let cls_idx = cp.add_class(exception_class);
                w.emit_u8_u16(0xbb, cls_idx, 1);
                w.emit_u8(0x59, 1);
                if let Some(msg) = message {
                    let sidx = cp.add_string(msg);
                    let init_ref =
                        cp.add_methodref(exception_class, "<init>", "(Ljava/lang/String;)V");
                    w.emit_ldc(sidx, 1);
                    w.emit_u8_u16(0xb7, init_ref, -2);
                } else {
                    let init_ref = cp.add_methodref(exception_class, "<init>", "()V");
                    w.emit_u8_u16(0xb7, init_ref, -1);
                }
                w.emit_u8(0xbf, -1);
            }
            JirTerminator::Rethrow(expr) => {
                Self::emit_expr(expr, slots, super_map, w, cp, bsms)?;
                Self::emit_receiver_cast_if_needed(
                    &expr.get_type(),
                    "java/lang/Throwable",
                    super_map,
                    w,
                    cp,
                );
                w.emit_u8(0xbf, -1);
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_cond_jump(
        lhs: &JirExpr,
        rhs: &JirExpr,
        predicate: JirCmp,
        inverted: bool,
        target: u32,
        slots: &HashMap<u32, (u16, JavaType)>,
        super_map: &ClassSuperMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
    ) -> JvmResult<()> {
        let lhs_ty = lhs.get_type();
        let rhs_ty = rhs.get_type();
        // Invert only the final jump when the true edge falls through.
        // Floating compares must keep the original unordered result: for
        // NaN, !(a < b) and a >= b have different truth values.
        let cmp = if inverted {
            predicate.invert()
        } else {
            predicate
        };

        if lhs_ty.is_reference() && matches!(rhs, JirExpr::ConstNull) {
            Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
            let op = if cmp == JirCmp::Eq { 0xc6 } else { 0xc7 };
            w.emit_branch(op, target, -1);
            return Ok(());
        }

        if rhs_ty.is_reference() && matches!(lhs, JirExpr::ConstNull) {
            Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
            let op = if cmp == JirCmp::Eq { 0xc6 } else { 0xc7 };
            w.emit_branch(op, target, -1);
            return Ok(());
        }

        if !lhs_ty.is_reference() && matches!(rhs, JirExpr::ConstNull) {
            if lhs_ty == JavaType::Long {
                Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                w.emit_u8(0x09, 2);
                w.emit_u8(0x94, -3);
            } else {
                Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed(&lhs_ty, &JavaType::Int, w, cp);
            }
            let op = Self::single_zero_branch_op(cmp);
            w.emit_branch(op, target, -1);
            return Ok(());
        }

        if lhs_ty.is_reference() || rhs_ty.is_reference() {
            let obj_ty = JavaType::Object("java/lang/Object".to_string());
            Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
            Self::emit_coerce_if_needed(&lhs_ty, &obj_ty, w, cp);
            Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
            Self::emit_coerce_if_needed(&rhs_ty, &obj_ty, w, cp);
            let op = if cmp == JirCmp::Eq { 0xa5 } else { 0xa6 };
            w.emit_branch(op, target, -2);
            return Ok(());
        }

        if lhs_ty == JavaType::Double || rhs_ty == JavaType::Double {
            Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
            Self::emit_coerce_if_needed(&lhs_ty, &JavaType::Double, w, cp);
            Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
            Self::emit_coerce_if_needed(&rhs_ty, &JavaType::Double, w, cp);
            let cmp_op = match predicate {
                JirCmp::Lt | JirCmp::Le | JirCmp::UnsignedLt | JirCmp::UnsignedLe => 0x98,
                _ => 0x97,
            };
            w.emit_u8(cmp_op, -3);
            let br_op = Self::single_zero_branch_op(cmp);
            w.emit_branch(br_op, target, -1);
            return Ok(());
        }

        if lhs_ty == JavaType::Float || rhs_ty == JavaType::Float {
            Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
            Self::emit_coerce_if_needed(&lhs_ty, &JavaType::Float, w, cp);
            Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
            Self::emit_coerce_if_needed(&rhs_ty, &JavaType::Float, w, cp);
            let cmp_op = match predicate {
                JirCmp::Lt | JirCmp::Le | JirCmp::UnsignedLt | JirCmp::UnsignedLe => 0x96,
                _ => 0x95,
            };
            w.emit_u8(cmp_op, -1);
            let br_op = Self::single_zero_branch_op(cmp);
            w.emit_branch(br_op, target, -1);
            return Ok(());
        }

        if lhs_ty == JavaType::Long || rhs_ty == JavaType::Long {
            Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
            Self::emit_coerce_if_needed(&lhs_ty, &JavaType::Long, w, cp);
            if let JirExpr::ConstInt(n @ (0 | 1)) = rhs {
                w.emit_u8(0x09 + *n as u8, 2);
            } else {
                Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                Self::emit_coerce_if_needed(&rhs_ty, &JavaType::Long, w, cp);
            }
            if matches!(
                cmp,
                JirCmp::UnsignedLt | JirCmp::UnsignedLe | JirCmp::UnsignedGt | JirCmp::UnsignedGe
            ) {
                let mref = cp.add_methodref("java/lang/Long", "compareUnsigned", "(JJ)I");
                w.emit_u8_u16(0xb8, mref, -3);
            } else {
                w.emit_u8(0x94, -3);
            }
            let op = Self::single_zero_branch_op(cmp);
            w.emit_branch(op, target, -1);
            return Ok(());
        }

        match cmp {
            JirCmp::UnsignedLt | JirCmp::UnsignedLe | JirCmp::UnsignedGt | JirCmp::UnsignedGe => {
                Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                let mref = cp.add_methodref("java/lang/Integer", "compareUnsigned", "(II)I");
                w.emit_u8_u16(0xb8, mref, -1);
                let op = Self::single_zero_branch_op(cmp);
                w.emit_branch(op, target, -1);
            }
            _ => {
                if matches!(cmp, JirCmp::Eq | JirCmp::Ne)
                    && matches!(lhs, JirExpr::InstanceOf { .. })
                    && matches!(rhs, JirExpr::ConstInt(1))
                {
                    Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                    let op = if cmp == JirCmp::Eq { 0x9a } else { 0x99 };
                    w.emit_branch(op, target, -1);
                } else if matches!(cmp, JirCmp::Eq | JirCmp::Ne)
                    && matches!(rhs, JirExpr::InstanceOf { .. })
                    && matches!(lhs, JirExpr::ConstInt(1))
                {
                    Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                    let op = if cmp == JirCmp::Eq { 0x9a } else { 0x99 };
                    w.emit_branch(op, target, -1);
                } else if matches!(rhs, JirExpr::ConstInt(0)) {
                    Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                    let op = Self::single_zero_branch_op(cmp);
                    w.emit_branch(op, target, -1);
                } else if matches!(lhs, JirExpr::ConstInt(0)) {
                    Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                    let flipped = Self::flip_cmp_operands(cmp);
                    let op = Self::single_zero_branch_op(flipped);
                    w.emit_branch(op, target, -1);
                } else {
                    Self::emit_expr(lhs, slots, super_map, w, cp, bsms)?;
                    Self::emit_expr(rhs, slots, super_map, w, cp, bsms)?;
                    let op = match cmp {
                        JirCmp::Eq => 0x9f,
                        JirCmp::Ne => 0xa0,
                        JirCmp::Lt => 0xa1,
                        JirCmp::Ge => 0xa2,
                        JirCmp::Gt => 0xa3,
                        JirCmp::Le => 0xa4,
                        _ => unreachable!(),
                    };
                    w.emit_branch(op, target, -2);
                }
            }
        }
        Ok(())
    }

    fn flip_cmp_operands(cmp: JirCmp) -> JirCmp {
        match cmp {
            JirCmp::Eq => JirCmp::Eq,
            JirCmp::Ne => JirCmp::Ne,
            JirCmp::Lt => JirCmp::Gt,
            JirCmp::Le => JirCmp::Ge,
            JirCmp::Gt => JirCmp::Lt,
            JirCmp::Ge => JirCmp::Le,
            JirCmp::UnsignedLt => JirCmp::UnsignedGt,
            JirCmp::UnsignedLe => JirCmp::UnsignedGe,
            JirCmp::UnsignedGt => JirCmp::UnsignedLt,
            JirCmp::UnsignedGe => JirCmp::UnsignedLe,
        }
    }

    fn single_zero_branch_op(cmp: JirCmp) -> u8 {
        match cmp {
            JirCmp::Eq => 0x99,
            JirCmp::Ne => 0x9a,
            JirCmp::Lt | JirCmp::UnsignedLt => 0x9b,
            JirCmp::Ge | JirCmp::UnsignedGe => 0x9c,
            JirCmp::Gt | JirCmp::UnsignedGt => 0x9d,
            JirCmp::Le | JirCmp::UnsignedLe => 0x9e,
        }
    }

    fn is_subclass_of(sub: &str, sup: &str, super_map: &ClassSuperMap) -> bool {
        if sub == sup || sup == "java/lang/Object" {
            return true;
        }
        let mut visited: HashSet<&str> = HashSet::new();
        let mut queue: Vec<&str> = vec![sub];
        let mut qi = 0usize;
        while qi < queue.len() {
            let cur = queue[qi];
            qi += 1;
            if !visited.insert(cur) {
                continue;
            }
            if cur == sup {
                return true;
            }
            if let Some((parent, ifaces)) = super_map.get(cur) {
                if let Some(p) = parent
                    && p != "java/lang/Object"
                    && p != cur
                {
                    queue.push(p.as_str());
                }
                for iface in ifaces {
                    queue.push(iface.as_str());
                }
            }
        }
        false
    }

    fn emit_receiver_cast_if_needed(
        from: &JavaType,
        owner: &str,
        super_map: &ClassSuperMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
    ) {
        if !from.is_reference() {
            if from.is_wide() {
                w.emit_u8(0x58, -2);
            } else {
                w.emit_u8(0x57, -1);
            }
            w.emit_u8(0x01, 1);
            if owner != "java/lang/Object" {
                let cidx = cp.add_class(owner);
                w.emit_u8_u16(0xc0, cidx, 0);
            }
            return;
        }
        if owner == "java/lang/Object" || *from == JavaType::Null {
            return;
        }
        if let JavaType::Object(from_cls) = from
            && (from_cls == owner || Self::is_subclass_of(from_cls, owner, super_map))
        {
            return;
        }
        let cidx = cp.add_class(owner);
        w.emit_u8_u16(0xc0, cidx, 0);
    }

    fn emit_array_cast_if_needed(
        from: &JavaType,
        elem_type: &JavaType,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
    ) {
        if !from.is_reference() {
            if from.is_wide() {
                w.emit_u8(0x58, -2);
            } else {
                w.emit_u8(0x57, -1);
            }
            w.emit_u8(0x01, 1);
            let arr_desc = JavaType::Array(Box::new(elem_type.clone())).get_descriptor();
            let cidx = cp.add_class(&arr_desc);
            w.emit_u8_u16(0xc0, cidx, 0);
            return;
        }
        if *from == JavaType::Null {
            return;
        }
        if let JavaType::Array(actual_elem) = from {
            let compatible = actual_elem.as_ref() == elem_type
                || (matches!(actual_elem.as_ref(), JavaType::Boolean | JavaType::Byte)
                    && matches!(elem_type, JavaType::Boolean | JavaType::Byte))
                || (actual_elem.is_reference() && elem_type.is_reference());
            if compatible {
                return;
            }
        }
        let arr_desc = JavaType::Array(Box::new(elem_type.clone())).get_descriptor();
        let cidx = cp.add_class(&arr_desc);
        w.emit_u8_u16(0xc0, cidx, 0);
    }

    fn emit_default_value(ty: &JavaType, w: &mut CodeWriter) {
        match ty {
            JavaType::Long => w.emit_u8(0x09, 2),
            JavaType::Float => w.emit_u8(0x0b, 1),
            JavaType::Double => w.emit_u8(0x0e, 2),
            t if t.is_reference() => w.emit_u8(0x01, 1),
            _ => w.emit_u8(0x03, 1),
        }
    }

    fn emit_coerce_if_needed(
        from: &JavaType,
        to: &JavaType,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
    ) {
        Self::emit_coerce_if_needed_inner(from, to, None, w, cp);
    }

    fn emit_coerce_if_needed_with_supers(
        from: &JavaType,
        to: &JavaType,
        super_map: &ClassSuperMap,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
    ) {
        Self::emit_coerce_if_needed_inner(from, to, Some(super_map), w, cp);
    }

    fn emit_coerce_if_needed_inner(
        from: &JavaType,
        to: &JavaType,
        super_map: Option<&ClassSuperMap>,
        w: &mut CodeWriter,
        cp: &mut ConstantPool,
    ) {
        if from == to {
            return;
        }
        if from.is_int_like() && to.is_int_like() {
            return;
        }
        if !from.is_reference() && to.is_reference() {
            let target_is_obj = *to == JavaType::Object("java/lang/Object".to_string());
            if target_is_obj
                || *to == JavaType::Object("java/lang/Integer".to_string()) && from.is_int_like()
            {
                Self::emit_box_if_primitive(from, w, cp);
                return;
            }
            if *to == JavaType::Object("java/lang/Long".to_string()) && *from == JavaType::Long {
                Self::emit_box_if_primitive(from, w, cp);
                return;
            }
            if from.is_wide() {
                w.emit_u8(0x58, -2);
            } else {
                w.emit_u8(0x57, -1);
            }
            w.emit_u8(0x01, 1);
            return;
        }
        if from.is_reference() && !to.is_reference() {
            w.emit_u8(0x57, -1);
            Self::emit_default_value(to, w);
            return;
        }
        if from.is_int_like() && *to == JavaType::Long {
            w.emit_u8(0x85, 1);
        } else if from.is_int_like() && *to == JavaType::Float {
            w.emit_u8(0x86, 0);
        } else if from.is_int_like() && *to == JavaType::Double {
            w.emit_u8(0x87, 1);
        } else if *from == JavaType::Long && to.is_int_like() {
            w.emit_u8(0x88, -1);
        } else if *from == JavaType::Long && *to == JavaType::Float {
            w.emit_u8(0x89, -1);
        } else if *from == JavaType::Long && *to == JavaType::Double {
            w.emit_u8(0x8a, 0);
        } else if *from == JavaType::Float && to.is_int_like() {
            w.emit_u8(0x8b, 0);
        } else if *from == JavaType::Float && *to == JavaType::Long {
            w.emit_u8(0x8c, 1);
        } else if *from == JavaType::Float && *to == JavaType::Double {
            w.emit_u8(0x8d, 1);
        } else if *from == JavaType::Double && to.is_int_like() {
            w.emit_u8(0x8e, -1);
        } else if *from == JavaType::Double && *to == JavaType::Long {
            w.emit_u8(0x8f, 0);
        } else if *from == JavaType::Double && *to == JavaType::Float {
            w.emit_u8(0x90, -1);
        } else if from.is_reference()
            && to.is_reference()
            && *from != JavaType::Null
            && *to != JavaType::Object("java/lang/Object".to_string())
        {
            if let (JavaType::Object(from_cls), JavaType::Object(to_cls), Some(smap)) =
                (from, to, super_map)
                && Self::is_subclass_of(from_cls, to_cls, smap)
            {
                return;
            }
            let target_cls = cp.add_class(&to.get_internal_name());
            w.emit_u8_u16(0xc0, target_cls, 0);
        }
    }

    fn parse_descriptor(desc: &str) -> (Vec<JavaType>, JavaType) {
        let mut params = Vec::new();
        let bytes = desc.as_bytes();
        let mut i = if bytes.first() == Some(&b'(') { 1 } else { 0 };
        while i < bytes.len() && bytes[i] != b')' {
            let start = i;
            while i < bytes.len() && bytes[i] == b'[' {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b'L' {
                while i < bytes.len() && bytes[i] != b';' {
                    i += 1;
                }
            }
            if i < bytes.len() {
                i += 1;
            }
            params.push(JavaType::from_descriptor(&desc[start..i]));
        }
        let ret = if i < bytes.len() && bytes[i] == b')' {
            JavaType::from_descriptor(&desc[i + 1..])
        } else {
            JavaType::Unknown
        };
        (params, ret)
    }

    fn register_lambda_indy(
        info: &LambdaDesugarInfo,
        cp: &mut ConstantPool,
        bsms: &mut Vec<BootstrapMethodSpec>,
    ) -> u16 {
        let metafactory_ref = cp.add_methodref(
            "java/lang/invoke/LambdaMetafactory",
            "metafactory",
            "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;Ljava/lang/invoke/MethodType;Ljava/lang/invoke/MethodHandle;Ljava/lang/invoke/MethodType;)Ljava/lang/invoke/CallSite;",
        );
        let bsm_handle = cp.add_method_handle(6, metafactory_ref);
        let sam_type = cp.add_method_type(info.get_sam_descriptor());
        let impl_ref = cp.add_methodref(
            info.get_impl_owner(),
            info.get_impl_name(),
            info.get_impl_descriptor(),
        );
        let impl_kind = if info.is_impl_static() { 6 } else { 5 };
        let impl_handle = cp.add_method_handle(impl_kind, impl_ref);
        let inst_type = cp.add_method_type(info.get_sam_descriptor());

        let bsm_idx = bsms.len() as u16;
        bsms.push(BootstrapMethodSpec {
            bsm_ref: bsm_handle,
            args: vec![sam_type, impl_handle, inst_type],
        });

        let mut call_desc = String::from("(");
        for cty in info.get_captured_types() {
            call_desc.push_str(&cty.get_descriptor());
        }
        call_desc.push_str(&format!(")L{};", info.get_interface_name()));
        cp.add_invoke_dynamic(bsm_idx, info.get_sam_name(), &call_desc)
    }

    fn build_frame_locals(
        slot_vtypes: &[(u16, u16, VerificationType, u32)],
        param_id_set: &HashSet<u32>,
        active: &HashSet<u32>,
    ) -> Vec<VerificationType> {
        let mut locals: Vec<VerificationType> = Vec::with_capacity(slot_vtypes.len());
        for (_, sz, vt, lid) in slot_vtypes {
            if param_id_set.contains(lid) || active.contains(lid) {
                locals.push(vt.clone());
            } else {
                locals.push(VerificationType::Top);
                if *sz == 2 {
                    locals.push(VerificationType::Top);
                }
            }
        }
        while matches!(locals.last(), Some(VerificationType::Top)) {
            locals.pop();
        }
        locals
    }

    fn build_stack_map_table(
        frame_pcs: &BTreeMap<usize, (Vec<VerificationType>, Option<u16>)>,
        initial_vtypes: &[VerificationType],
    ) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(frame_pcs.len() as u16).to_be_bytes());
        let mut prev_pc: Option<usize> = None;
        let mut cur_locals: Vec<VerificationType> = initial_vtypes.to_vec();

        for (&pc, (target_locals, stack_cls)) in frame_pcs {
            let offset_delta = match prev_pc {
                None => pc as u16,
                Some(prev) => (pc - prev - 1) as u16,
            };
            prev_pc = Some(pc);

            if *target_locals == cur_locals {
                Self::write_same_or_stack1_frame(&mut out, offset_delta, *stack_cls);
            } else if stack_cls.is_none()
                && target_locals.len() > cur_locals.len()
                && target_locals.len() - cur_locals.len() <= 3
                && target_locals[..cur_locals.len()] == cur_locals[..]
            {
                let k = (target_locals.len() - cur_locals.len()) as u8;
                out.push(251 + k);
                out.extend_from_slice(&offset_delta.to_be_bytes());
                for loc in &target_locals[cur_locals.len()..] {
                    loc.write_to(&mut out);
                }
            } else if stack_cls.is_none()
                && cur_locals.len() > target_locals.len()
                && cur_locals.len() - target_locals.len() <= 3
                && cur_locals[..target_locals.len()] == target_locals[..]
            {
                let k = (cur_locals.len() - target_locals.len()) as u8;
                out.push(251 - k);
                out.extend_from_slice(&offset_delta.to_be_bytes());
            } else {
                out.push(255);
                out.extend_from_slice(&offset_delta.to_be_bytes());
                out.extend_from_slice(&(target_locals.len() as u16).to_be_bytes());
                for loc in target_locals {
                    loc.write_to(&mut out);
                }
                if let Some(cls_idx) = *stack_cls {
                    out.extend_from_slice(&1u16.to_be_bytes());
                    out.push(7);
                    out.extend_from_slice(&cls_idx.to_be_bytes());
                } else {
                    out.extend_from_slice(&0u16.to_be_bytes());
                }
            }
            cur_locals = target_locals.clone();
        }
        out
    }

    fn write_same_or_stack1_frame(out: &mut Vec<u8>, offset_delta: u16, stack_cls: Option<u16>) {
        match stack_cls {
            None => {
                if offset_delta <= 63 {
                    out.push(offset_delta as u8);
                } else {
                    out.push(251);
                    out.extend_from_slice(&offset_delta.to_be_bytes());
                }
            }
            Some(cls_idx) => {
                if offset_delta <= 63 {
                    out.push(64 + offset_delta as u8);
                } else {
                    out.push(247);
                    out.extend_from_slice(&offset_delta.to_be_bytes());
                }
                out.push(7);
                out.extend_from_slice(&cls_idx.to_be_bytes());
            }
        }
    }

    fn match_iinc(dst_id: u32, expr: &JirExpr) -> Option<i8> {
        let JirExpr::Binary {
            op,
            lhs,
            rhs,
            java_type,
        } = expr
        else {
            return None;
        };
        if *java_type != JavaType::Int {
            return None;
        }
        match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinaryOp::Add, JirExpr::Local(src, _), JirExpr::ConstInt(c)) if src.0 == dst_id => {
                i8::try_from(*c).ok()
            }
            (BinaryOp::Add, JirExpr::ConstInt(c), JirExpr::Local(src, _)) if src.0 == dst_id => {
                i8::try_from(*c).ok()
            }
            (BinaryOp::Sub, JirExpr::Local(src, _), JirExpr::ConstInt(c)) if src.0 == dst_id => {
                c.checked_neg().and_then(|v| i8::try_from(v).ok())
            }
            _ => None,
        }
    }

    /// The input consists of disjoint block ranges, each with its catches
    /// in JVM lookup order. Adjacent ranges can share their outer catches
    /// (a common suffix). Close inner catches first so the first matching
    /// clause at every instruction stays exactly the same.
    fn coalesce_exception_table(entries: &mut Vec<(u16, u16, u16, u16)>) {
        if entries.len() < 2 {
            return;
        }
        let mut ranges = BTreeMap::new();
        for &(start, end, handler, ty) in entries.iter() {
            ranges
                .entry((start, end))
                .or_insert_with(Vec::new)
                .push((handler, ty));
        }
        // Never sort partially overlapping input. Its original order may
        // encode priorities that cannot be expressed as nested regions.
        let mut previous_end = 0;
        for &(start, end) in ranges.keys() {
            if start < previous_end || start >= end {
                return;
            }
            previous_end = end;
        }

        entries.clear();
        let mut open: Vec<(u16, u16, u16, u16)> = Vec::new();
        for ((start, end), catches) in ranges {
            let shared = open
                .iter()
                .zip(catches.iter().rev())
                .take_while(|&(&(_, last, h, ty), &clause)| last == start && (h, ty) == clause)
                .count();
            entries.extend(open.drain(shared..).rev());
            for region in &mut open {
                region.1 = end;
            }
            for (handler, ty) in catches.into_iter().rev().skip(shared) {
                open.push((start, end, handler, ty));
            }
        }
        entries.extend(open.into_iter().rev());
    }

    fn collect_term_targets(term: &JirTerminator, out: &mut HashSet<u32>) {
        match term {
            JirTerminator::Goto(t) => {
                out.insert(t.0);
            }
            JirTerminator::CondBranch {
                true_target,
                false_target,
                ..
            } => {
                out.insert(true_target.0);
                out.insert(false_target.0);
            }
            JirTerminator::TableSwitch {
                targets,
                default_target,
                ..
            } => {
                for t in targets {
                    out.insert(t.0);
                }
                out.insert(default_target.0);
            }
            JirTerminator::LookupSwitch {
                cases,
                default_target,
                ..
            } => {
                for (_, t) in cases {
                    out.insert(t.0);
                }
                out.insert(default_target.0);
            }
            JirTerminator::Return(_)
            | JirTerminator::ThrowNew { .. }
            | JirTerminator::Rethrow(_) => {}
        }
    }

    fn collect_stmt_local_reads_def(stmt: &JirStmt, reads: &mut Vec<u32>) -> Option<u32> {
        match stmt {
            JirStmt::Assign { dst, expr } => {
                Self::collect_expr_local_reads(expr, reads);
                Some(dst.0)
            }
            JirStmt::StoreStatic { value, .. } => {
                Self::collect_expr_local_reads(value, reads);
                None
            }
            JirStmt::StoreField { object, value, .. } => {
                Self::collect_expr_local_reads(object, reads);
                Self::collect_expr_local_reads(value, reads);
                None
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::collect_expr_local_reads(array, reads);
                Self::collect_expr_local_reads(index, reads);
                Self::collect_expr_local_reads(value, reads);
                None
            }
            JirStmt::Invoke { dst, args, .. } | JirStmt::NewInstance { dst, args, .. } => {
                for a in args {
                    Self::collect_expr_local_reads(a, reads);
                }
                dst.map(|d| d.0)
            }
            JirStmt::StringConcat { dst, args, .. } => {
                for a in args {
                    Self::collect_expr_local_reads(a, reads);
                }
                Some(dst.0)
            }
            JirStmt::DiagnosticStub { .. } => None,
        }
    }

    fn collect_term_local_reads(term: &JirTerminator, reads: &mut Vec<u32>) {
        match term {
            JirTerminator::Goto(_)
            | JirTerminator::ThrowNew { .. }
            | JirTerminator::Return(None) => {}
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::collect_expr_local_reads(lhs, reads);
                Self::collect_expr_local_reads(rhs, reads);
            }
            JirTerminator::TableSwitch { index, .. } => {
                Self::collect_expr_local_reads(index, reads)
            }
            JirTerminator::LookupSwitch { key, .. } => Self::collect_expr_local_reads(key, reads),
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::collect_expr_local_reads(e, reads);
            }
        }
    }

    fn collect_expr_local_reads(expr: &JirExpr, reads: &mut Vec<u32>) {
        match expr {
            JirExpr::Local(id, _) => reads.push(id.0),
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => {
                Self::collect_expr_local_reads(object, reads);
            }
            JirExpr::LoadArray { array, index, .. } => {
                Self::collect_expr_local_reads(array, reads);
                Self::collect_expr_local_reads(index, reads);
            }
            JirExpr::LoadUtf16CharLE {
                byte_array,
                byte_index,
            } => {
                Self::collect_expr_local_reads(byte_array, reads);
                Self::collect_expr_local_reads(byte_index, reads);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::collect_expr_local_reads(lhs, reads);
                Self::collect_expr_local_reads(rhs, reads);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::collect_expr_local_reads(lhs, reads);
                Self::collect_expr_local_reads(rhs, reads);
                Self::collect_expr_local_reads(true_val, reads);
                Self::collect_expr_local_reads(false_val, reads);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    Self::collect_expr_local_reads(a, reads);
                }
            }
            JirExpr::ConstInt(_)
            | JirExpr::ConstLong(_)
            | JirExpr::ConstFloat(_)
            | JirExpr::ConstDouble(_)
            | JirExpr::ConstNull
            | JirExpr::ConstString(_)
            | JirExpr::ConstClass(_)
            | JirExpr::LoadStatic { .. }
            | JirExpr::NewObject(_) => {}
        }
    }

    fn wrap_abstract_method_blob(access_flags: u16, name_idx: u16, desc_idx: u16) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&access_flags.to_be_bytes());
        out.extend_from_slice(&name_idx.to_be_bytes());
        out.extend_from_slice(&desc_idx.to_be_bytes());
        out.extend_from_slice(&0u16.to_be_bytes());
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn wrap_method_blob(
        access_flags: u16,
        name_idx: u16,
        desc_idx: u16,
        code_attr_idx: u16,
        max_stack: u16,
        max_locals: u16,
        code: &[u8],
        exception_table: &[(u16, u16, u16, u16)],
        smt: Option<(u16, &[u8])>,
    ) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&access_flags.to_be_bytes());
        out.extend_from_slice(&name_idx.to_be_bytes());
        out.extend_from_slice(&desc_idx.to_be_bytes());
        out.extend_from_slice(&1u16.to_be_bytes());

        let mut code_body = Vec::new();
        code_body.extend_from_slice(&max_stack.to_be_bytes());
        code_body.extend_from_slice(&max_locals.to_be_bytes());
        code_body.extend_from_slice(&(code.len() as u32).to_be_bytes());
        code_body.extend_from_slice(code);
        code_body.extend_from_slice(&(exception_table.len() as u16).to_be_bytes());
        for &(start_pc, end_pc, handler_pc, catch_type) in exception_table {
            code_body.extend_from_slice(&start_pc.to_be_bytes());
            code_body.extend_from_slice(&end_pc.to_be_bytes());
            code_body.extend_from_slice(&handler_pc.to_be_bytes());
            code_body.extend_from_slice(&catch_type.to_be_bytes());
        }
        if let Some((smt_idx, smt_bytes)) = smt {
            code_body.extend_from_slice(&1u16.to_be_bytes());
            code_body.extend_from_slice(&smt_idx.to_be_bytes());
            code_body.extend_from_slice(&(smt_bytes.len() as u32).to_be_bytes());
            code_body.extend_from_slice(smt_bytes);
        } else {
            code_body.extend_from_slice(&0u16.to_be_bytes());
        }

        out.extend_from_slice(&code_attr_idx.to_be_bytes());
        out.extend_from_slice(&(code_body.len() as u32).to_be_bytes());
        out.extend_from_slice(&code_body);
        out
    }
}
