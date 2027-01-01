use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use g2b_svm::{HubKind, SvmMetadata};
use serde::{Deserialize, Serialize};

use crate::parallel::ParallelRunner;
use crate::types::sanitize_internal_name;
use crate::{
    FieldSpec, JavaType, JirClass, JirExpr, JirMethod, JirStmt, JirTerminator, SystemStream,
};

mod streams;

pub const SWING_EVENT_OBJECT: u8 = 1 << 0;
pub const SWING_JFRAME: u8 = 1 << 1;
pub const SWING_JDIALOG: u8 = 1 << 2;
pub const SWING_JROOT_PANE: u8 = 1 << 3;
pub const SWING_COMPONENT: u8 = 1 << 4;
pub const SWING_JCOMPONENT: u8 = 1 << 5;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FieldPrimEvidence {
    pub seen_load_u8: bool,
    pub seen_load_i8: bool,
    pub seen_w1: bool,
    pub seen_load_u16: bool,
    pub seen_load_i16: bool,
    pub seen_w2: bool,
    pub seen_store_1: bool,
    pub seen_store_2: bool,
    pub seen_non_bool: bool,
    pub seen_int32: bool,
    pub seen_int64: bool,
    pub seen_float32: bool,
    pub seen_float64: bool,
}

impl FieldPrimEvidence {
    pub fn merge(&mut self, other: &FieldPrimEvidence) {
        self.seen_load_u8 |= other.seen_load_u8;
        self.seen_load_i8 |= other.seen_load_i8;
        self.seen_w1 |= other.seen_w1;
        self.seen_load_u16 |= other.seen_load_u16;
        self.seen_load_i16 |= other.seen_load_i16;
        self.seen_w2 |= other.seen_w2;
        self.seen_store_1 |= other.seen_store_1;
        self.seen_store_2 |= other.seen_store_2;
        self.seen_non_bool |= other.seen_non_bool;
        self.seen_int32 |= other.seen_int32;
        self.seen_int64 |= other.seen_int64;
        self.seen_float32 |= other.seen_float32;
        self.seen_float64 |= other.seen_float64;
    }

    pub fn resolve_primitive_type(
        &self,
        fallback: &JavaType,
        heap_non_bool_byte: bool,
    ) -> JavaType {
        if self.seen_float64 && !self.seen_int64 && !self.seen_int32 {
            return JavaType::Double;
        }
        if self.seen_float32 && !self.seen_int32 && !self.seen_int64 {
            return JavaType::Float;
        }
        if self.seen_int64 {
            return JavaType::Long;
        }
        if self.seen_int32 {
            return JavaType::Int;
        }
        if self.seen_load_u16 || self.seen_load_i16 || self.seen_w2 || self.seen_store_2 {
            if self.seen_load_u16 && !self.seen_load_i16 {
                return JavaType::Char;
            }
            return JavaType::Short;
        }
        if self.seen_load_u8 || self.seen_load_i8 || self.seen_w1 || self.seen_store_1 {
            if !self.seen_load_i8
                && !self.seen_non_bool
                && !heap_non_bool_byte
                && (self.seen_load_u8 || self.seen_w1 || self.seen_store_1)
            {
                return JavaType::Boolean;
            }
            return JavaType::Byte;
        }
        fallback.clone()
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FieldResolveStats {
    fields_hoisted_to_super: usize,
    ref_fields_refined: usize,
    prim_fields_refined: usize,
    reflected_fields_applied: usize,
    field_accesses_rewritten: usize,
    #[serde(skip)]
    resolved_ref_fields: HashMap<(String, usize), (String, JavaType)>,
}

impl FieldResolveStats {
    pub fn get_fields_hoisted_to_super(&self) -> usize {
        self.fields_hoisted_to_super
    }

    pub fn get_ref_fields_refined(&self) -> usize {
        self.ref_fields_refined
    }

    pub fn get_prim_fields_refined(&self) -> usize {
        self.prim_fields_refined
    }

    pub fn get_reflected_fields_applied(&self) -> usize {
        self.reflected_fields_applied
    }

    pub fn get_field_accesses_rewritten(&self) -> usize {
        self.field_accesses_rewritten
    }

    pub fn get_resolved_ref_fields(&self) -> &HashMap<(String, usize), (String, JavaType)> {
        &self.resolved_ref_fields
    }
}

#[derive(Debug, Clone)]
struct HubFieldMeta {
    super_name: Option<String>,
    interfaces: Vec<String>,
    is_public: bool,
    is_interface: bool,
    is_exported: bool,
    instance_size: Option<u32>,
    has_reference_map: bool,
    reference_offsets: HashSet<usize>,
    monitor_offset: usize,
    reflected_instance_fields: HashMap<usize, (String, JavaType, u32)>,
    swing_flags: u8,
}

#[derive(Debug, Clone, Default)]
pub struct FieldSkeleton {
    hubs: HashMap<String, HubFieldMeta>,
    enum_const_by_heap_off: HashMap<usize, (String, String, String)>,
    system_streams: HashMap<usize, SystemStream>,
    seeded_ref_fields: HashMap<String, HashMap<usize, JavaType>>,
    min_concrete_instance_size: HashMap<String, usize>,
    subclasses_by_super: HashMap<String, Vec<String>>,
    public_class_cache: HashMap<String, String>,
    sampled_heap_obs: HashMap<(String, usize), (Vec<JavaType>, bool)>,
    has_sampled_heap_obs: bool,
}

impl FieldSkeleton {
    pub fn from_metadata(meta: &SvmMetadata, exported_internal: &HashSet<String>) -> Self {
        let mut hubs: HashMap<String, HubFieldMeta> = HashMap::with_capacity(meta.get_hubs().len());
        let mut enum_const_by_heap_off: HashMap<usize, (String, String, String)> = HashMap::new();
        let mut exported_hub_offsets: HashSet<usize> = HashSet::new();
        let mut hub_off_to_internal: HashMap<usize, String> = HashMap::new();

        let mut raw_hub_by_name: HashMap<&str, &g2b_svm::DynamicHubInfo> =
            HashMap::with_capacity(meta.get_hubs().len());
        for hub in meta.get_hubs() {
            if !hub.is_primitive() {
                raw_hub_by_name.insert(hub.get_name(), hub);
            }
        }

        for hub in meta.get_hubs() {
            if hub.is_primitive() {
                continue;
            }
            let raw_internal = hub.get_name().replace('.', "/");
            let internal = sanitize_internal_name(hub.get_name());
            let is_remapped_internal =
                internal != raw_internal && !hub.get_name().contains("$$Lambda/");
            if is_remapped_internal && hubs.contains_key(&internal) {
                continue;
            }
            let is_exported = exported_internal.contains(&internal);
            if is_exported && !hub.is_interface() && !hub.is_array() {
                exported_hub_offsets.insert(hub.get_heap_offset());
                hub_off_to_internal.insert(hub.get_heap_offset(), internal.clone());
            }
            let mut super_name = None;
            let mut raw_sup = hub.get_super_name();
            for _ in 0..32 {
                let Some(rs) = raw_sup else {
                    break;
                };
                let rs_raw_int = rs.replace('.', "/");
                let rs_san = sanitize_internal_name(rs);
                if rs_san == rs_raw_int || rs.contains("$$Lambda/") {
                    if rs_san != internal {
                        super_name = Some(rs_san);
                    }
                    break;
                }
                raw_sup = raw_hub_by_name.get(rs).and_then(|sh| sh.get_super_name());
            }
            let interfaces: Vec<String> = hub
                .get_interfaces()
                .iter()
                .filter_map(|s| {
                    let s_raw = s.replace('.', "/");
                    let s_san = sanitize_internal_name(s);
                    if (s_san == s_raw || s.contains("$$Lambda/")) && s_san != internal {
                        Some(s_san)
                    } else {
                        None
                    }
                })
                .collect();
            let instance_size = match hub.get_layout_encoding().decode_kind() {
                HubKind::PureInstance { instance_size } => Some(instance_size),
                _ => None,
            };
            let reference_offsets: HashSet<usize> =
                hub.get_reference_offsets().iter().copied().collect();

            let mut reflected_instance_fields: HashMap<usize, (String, JavaType, u32)> =
                HashMap::new();
            for rf in hub.get_reflected_fields() {
                if !rf.is_static() && rf.get_offset() >= 4 {
                    let jty = Self::svm_type_name_to_java_type(rf.get_type_name());
                    reflected_instance_fields.insert(
                        rf.get_offset() as usize,
                        (rf.get_name().to_string(), jty, rf.get_modifiers()),
                    );
                }
            }

            if is_exported && hub.get_super_name() == Some("java.lang.Enum") {
                let desc = format!("L{internal};");
                for ec in hub.get_enum_constants() {
                    if Self::is_valid_java_field_name(ec.get_name()) {
                        enum_const_by_heap_off.insert(
                            ec.get_heap_offset(),
                            (internal.clone(), ec.get_name().to_string(), desc.clone()),
                        );
                    }
                }
            }

            if !is_remapped_internal {
                hubs.insert(
                    internal,
                    HubFieldMeta {
                        super_name,
                        interfaces,
                        is_public: (hub.get_modifiers() & 0x0001) != 0,
                        is_interface: hub.is_interface(),
                        is_exported,
                        instance_size,
                        has_reference_map: hub.has_decoded_reference_map(),
                        reference_offsets,
                        monitor_offset: hub.get_monitor_offset() as usize,
                        reflected_instance_fields,
                        swing_flags: 0,
                    },
                );
            }
        }

        let mut abstract_ref_intersections: HashMap<String, HashSet<usize>> = HashMap::new();
        for cm in hubs.values() {
            if !cm.has_reference_map || cm.is_interface {
                continue;
            }
            let mut cur = cm.super_name.as_deref();
            for _ in 0..64 {
                let Some(anc) = cur else {
                    break;
                };
                let Some(am) = hubs.get(anc) else {
                    break;
                };
                if !am.has_reference_map && !am.is_interface && anc != "java/lang/Object" {
                    abstract_ref_intersections
                        .entry(anc.to_string())
                        .and_modify(|acc| acc.retain(|off| cm.reference_offsets.contains(off)))
                        .or_insert_with(|| cm.reference_offsets.clone());
                }
                if am.super_name.as_deref() == Some(anc) {
                    break;
                }
                cur = am.super_name.as_deref();
            }
        }
        for (anc, offs) in abstract_ref_intersections {
            if let Some(am) = hubs.get_mut(&anc)
                && !am.has_reference_map
                && !offs.is_empty()
            {
                am.has_reference_map = true;
                am.reference_offsets = offs;
            }
        }

        let mut skel = Self {
            hubs,
            enum_const_by_heap_off,
            ..Self::default()
        };
        skel.rebuild_caches();
        skel.system_streams = streams::discover(meta, &skel);
        skel.seed_from_metadata(meta, &exported_hub_offsets, &hub_off_to_internal);
        skel
    }

    pub fn from_classes(classes: &[JirClass]) -> Self {
        let mut hubs: HashMap<String, HubFieldMeta> = HashMap::with_capacity(classes.len());
        for cls in classes {
            let internal = cls.get_internal_name().to_string();
            let is_interface = (cls.get_access_flags() & 0x0200) != 0;
            hubs.insert(
                internal,
                HubFieldMeta {
                    super_name: Some(cls.get_super_name().to_string()),
                    interfaces: cls.get_interfaces().to_vec(),
                    is_public: true,
                    is_interface,
                    is_exported: true,
                    instance_size: None,
                    has_reference_map: false,
                    reference_offsets: HashSet::new(),
                    monitor_offset: 0,
                    reflected_instance_fields: HashMap::new(),
                    swing_flags: 0,
                },
            );
        }
        let mut skel = Self {
            hubs,
            ..Self::default()
        };
        skel.rebuild_caches();
        skel
    }

    pub fn register_synthetic_ref_map(&mut self, internal_name: &str, offsets: &[usize]) {
        if let Some(m) = self.hubs.get_mut(internal_name) {
            m.has_reference_map = true;
            m.reference_offsets = offsets.iter().copied().collect();
        }
    }

    pub fn register_jdk_super_size(
        &mut self,
        internal_name: &str,
        super_name: Option<String>,
        instance_size: u32,
    ) {
        self.hubs.insert(
            internal_name.to_string(),
            HubFieldMeta {
                super_name,
                interfaces: Vec::new(),
                is_public: true,
                is_interface: false,
                is_exported: false,
                instance_size: Some(instance_size),
                has_reference_map: false,
                reference_offsets: HashSet::new(),
                monitor_offset: 0,
                reflected_instance_fields: HashMap::new(),
                swing_flags: 0,
            },
        );
        self.rebuild_caches();
    }

    fn rebuild_caches(&mut self) {
        let mut subclasses: HashMap<String, Vec<String>> = HashMap::new();
        let mut min_sizes: HashMap<String, usize> = HashMap::with_capacity(self.hubs.len());

        for (cname, cm) in &self.hubs {
            if let Some(ref sup) = cm.super_name
                && sup != cname
            {
                subclasses
                    .entry(sup.clone())
                    .or_default()
                    .push(cname.clone());
            }
            if let Some(sz) = cm.instance_size {
                let s = sz as usize;
                let mut cur = Some(cname.as_str());
                let mut guard = 0usize;
                while let Some(c) = cur {
                    guard += 1;
                    if guard > 64 {
                        break;
                    }
                    min_sizes
                        .entry(c.to_string())
                        .and_modify(|existing| *existing = (*existing).min(s))
                        .or_insert(s);
                    cur = self.hubs.get(c).and_then(|m| m.super_name.as_deref());
                }
            }
        }

        let mut swing_flags_map: HashMap<String, u8> = HashMap::with_capacity(self.hubs.len());
        let mut pub_cache: HashMap<String, String> = HashMap::with_capacity(self.hubs.len());
        for cname in self.hubs.keys() {
            let mut flags = 0u8;
            let mut cur = Some(cname.as_str());
            let mut guard = 0usize;
            let mut found_pub: Option<String> = None;
            while let Some(c) = cur {
                guard += 1;
                if guard > 64 {
                    break;
                }
                if found_pub.is_none()
                    && (c == "java/lang/Object" || self.is_class_publicly_accessible(c))
                {
                    found_pub = Some(c.to_string());
                }
                match c {
                    "java/util/EventObject" => flags |= SWING_EVENT_OBJECT,
                    "javax/swing/JFrame" => flags |= SWING_JFRAME,
                    "javax/swing/JDialog" => flags |= SWING_JDIALOG,
                    "javax/swing/JRootPane" => flags |= SWING_JROOT_PANE,
                    "java/awt/Component" => flags |= SWING_COMPONENT,
                    "javax/swing/JComponent" => flags |= SWING_JCOMPONENT,
                    _ => {}
                }
                cur = self.hubs.get(c).and_then(|m| m.super_name.as_deref());
            }
            swing_flags_map.insert(cname.clone(), flags);
            pub_cache.insert(
                cname.clone(),
                found_pub.unwrap_or_else(|| "java/lang/Object".to_string()),
            );
        }
        for (cname, flags) in swing_flags_map {
            if let Some(m) = self.hubs.get_mut(&cname) {
                m.swing_flags = flags;
            }
        }

        self.subclasses_by_super = subclasses;
        self.min_concrete_instance_size = min_sizes;
        self.public_class_cache = pub_cache;
    }

    pub fn is_swing_subtype(&self, cls: &str, flag: u8) -> bool {
        if let Some(m) = self.hubs.get(cls) {
            return (m.swing_flags & flag) != 0;
        }
        match flag {
            SWING_EVENT_OBJECT => cls == "java/util/EventObject",
            SWING_JFRAME => cls == "javax/swing/JFrame",
            SWING_JDIALOG => cls == "javax/swing/JDialog",
            SWING_JROOT_PANE => cls == "javax/swing/JRootPane",
            SWING_COMPONENT => cls == "java/awt/Component",
            SWING_JCOMPONENT => cls == "javax/swing/JComponent",
            _ => false,
        }
    }

    fn collect_descendants(&self, anc: &str) -> Vec<&str> {
        let mut out: Vec<&str> = Vec::new();
        let mut stack: Vec<&str> = Vec::new();
        if let Some(children) = self.subclasses_by_super.get(anc) {
            for ch in children {
                stack.push(ch.as_str());
            }
        }
        let mut seen: HashSet<&str> = HashSet::new();
        while let Some(cur) = stack.pop() {
            if cur == anc || !seen.insert(cur) {
                continue;
            }
            out.push(cur);
            if let Some(children) = self.subclasses_by_super.get(cur) {
                for ch in children {
                    stack.push(ch.as_str());
                }
            }
        }
        out
    }

    pub fn set_seeded_ref_field(&mut self, owner: String, offset: usize, ty: JavaType) {
        if ty.is_reference()
            && ty != JavaType::Null
            && ty != JavaType::Object("java/lang/Object".to_string())
        {
            self.seeded_ref_fields
                .entry(owner)
                .or_default()
                .insert(offset, ty);
        }
    }

    pub fn get_seeded_ref_field(&self, owner: &str, offset: usize) -> Option<&JavaType> {
        if self.seeded_ref_fields.is_empty() {
            return None;
        }
        let mut cur = Some(owner);
        let mut guard = 0usize;
        while let Some(c) = cur {
            guard += 1;
            if guard > 64 {
                break;
            }
            if let Some(ty) = self.seeded_ref_fields.get(c).and_then(|m| m.get(&offset)) {
                return Some(ty);
            }
            cur = self.hubs.get(c).and_then(|m| m.super_name.as_deref());
        }
        None
    }

    pub fn get_all_ancestors(&self, owner: &str) -> Vec<String> {
        let mut out = Vec::new();
        let mut visited: HashSet<&str> = HashSet::new();
        let mut queue: Vec<&str> = vec![owner];
        let mut qi = 0;
        while qi < queue.len() {
            let cur = queue[qi];
            qi += 1;
            if !visited.insert(cur) {
                continue;
            }
            if cur != owner {
                out.push(cur.to_string());
            }
            if let Some(m) = self.hubs.get(cur) {
                if let Some(ref sup) = m.super_name {
                    queue.push(sup.as_str());
                }
                for iface in &m.interfaces {
                    queue.push(iface.as_str());
                }
            }
        }
        out
    }

    pub fn get_nearest_jdk_super_boundary(&self, owner: &str) -> Option<(String, usize)> {
        let mut cur = owner;
        for _ in 0..64 {
            let m = self.hubs.get(cur)?;
            if !m.is_exported || m.is_interface {
                break;
            }
            let last_exported = cur.to_string();
            let sup = m.super_name.as_ref()?;
            if sup == "java/lang/Object" || sup == cur {
                return None;
            }
            if self
                .hubs
                .get(sup.as_str())
                .is_some_and(|sm| sm.is_exported && !sm.is_interface)
            {
                cur = sup.as_str();
                continue;
            }
            let mut jdk_cur = Some(sup.as_str());
            for _ in 0..32 {
                let Some(jc) = jdk_cur else {
                    break;
                };
                if jc == "java/lang/Object" {
                    break;
                }
                if let Some(jm) = self.hubs.get(jc) {
                    if let Some(sz) = jm.instance_size
                        && sz > 4
                    {
                        return Some((last_exported, sz as usize));
                    }
                    jdk_cur = jm.super_name.as_deref();
                } else {
                    break;
                }
            }
            return None;
        }
        None
    }

    pub fn export_class_hierarchy(&self) -> HashMap<String, (Option<String>, Vec<String>)> {
        self.hubs
            .iter()
            .map(|(k, m)| (k.clone(), (m.super_name.clone(), m.interfaces.clone())))
            .collect()
    }

    fn seed_from_metadata(
        &mut self,
        meta: &SvmMetadata,
        exported_hub_offsets: &HashSet<usize>,
        hub_off_to_internal: &HashMap<usize, String>,
    ) {
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        let mut reflected_entries: Vec<(String, usize, JavaType)> = Vec::new();
        for (cls, m) in &self.hubs {
            for (&off, (_, jty, _)) in &m.reflected_instance_fields {
                if jty.is_reference() {
                    let pub_ty = self.to_public_accessible_type(jty);
                    if pub_ty != obj_ty && pub_ty != JavaType::Null {
                        reflected_entries.push((cls.clone(), off, pub_ty));
                    }
                }
            }
        }
        for (cls, off, ty) in reflected_entries {
            self.seeded_ref_fields
                .entry(cls)
                .or_default()
                .insert(off, ty);
        }

        if exported_hub_offsets.is_empty() {
            self.has_sampled_heap_obs = true;
            return;
        }
        let raw_obs = meta.sample_heap_instance_fields(exported_hub_offsets);
        let mut obs_by_canon: HashMap<(String, usize), Vec<JavaType>> = HashMap::new();
        for ((h_off, f_off), obs) in raw_obs {
            let Some(cname) = hub_off_to_internal.get(&h_off) else {
                continue;
            };
            let all_pub_types: Vec<JavaType> = obs
                .get_ref_class_names()
                .iter()
                .map(|n| {
                    let raw_ty = Self::svm_type_name_to_java_type(n);
                    self.to_public_accessible_type(&raw_ty)
                })
                .collect();
            self.sampled_heap_obs.insert(
                (cname.clone(), f_off),
                (all_pub_types.clone(), obs.has_non_bool_byte()),
            );
            let types: Vec<JavaType> = all_pub_types
                .into_iter()
                .filter(|t| t.is_reference() && *t != JavaType::Null && *t != obj_ty)
                .collect();
            if types.is_empty() {
                continue;
            }
            let canon = self.resolve_canonical_ref_owner(cname, f_off);
            obs_by_canon
                .entry((canon, f_off))
                .or_default()
                .extend(types);
        }
        self.has_sampled_heap_obs = true;
        for ((canon, off), types) in obs_by_canon {
            if self
                .seeded_ref_fields
                .get(&canon)
                .is_some_and(|m| m.contains_key(&off))
                || types.is_empty()
            {
                continue;
            }
            let mut lca = types[0].clone();
            for t in &types[1..] {
                lca = self.lca_type(&lca, t);
            }
            if lca != obj_ty && lca != JavaType::Null {
                self.seeded_ref_fields
                    .entry(canon)
                    .or_default()
                    .insert(off, lca);
            }
        }
    }

    pub fn is_known_reference_offset(&self, owner: &str, offset: usize) -> Option<bool> {
        let m = self.hubs.get(owner)?;
        if m.has_reference_map {
            Some(m.reference_offsets.contains(&offset))
        } else {
            None
        }
    }

    pub fn is_monitor_offset(&self, owner: &str, offset: usize) -> bool {
        self.hubs
            .get(owner)
            .is_some_and(|m| m.monitor_offset != 0 && m.monitor_offset == offset)
    }

    pub fn is_interface_class(&self, owner: &str) -> bool {
        self.hubs.get(owner).is_some_and(|m| m.is_interface)
    }

    pub fn get_min_concrete_instance_size(&self, owner: &str) -> Option<usize> {
        let m = self.hubs.get(owner)?;
        if let Some(sz) = m.instance_size {
            return Some(sz as usize);
        }
        self.min_concrete_instance_size.get(owner).copied()
    }

    pub fn get_jdk_ancestors(&self, owner: &str) -> Vec<String> {
        self.get_jdk_ancestors_with(owner, crate::JdkApiCatalog::system())
    }

    pub(crate) fn get_jdk_ancestors_with(
        &self,
        owner: &str,
        jdk: &crate::JdkSymbols,
    ) -> Vec<String> {
        let mut out = Vec::new();
        let mut visited: HashSet<&str> = HashSet::new();
        let mut queue: Vec<&str> = vec![owner];
        let mut qi = 0;
        while qi < queue.len() {
            let cur = queue[qi];
            qi += 1;
            if !visited.insert(cur) {
                continue;
            }
            if cur != owner && jdk.contains_class(cur) {
                out.push(cur.to_string());
            }
            if let Some(m) = self.hubs.get(cur) {
                if let Some(ref sup) = m.super_name {
                    queue.push(sup.as_str());
                }
                for iface in &m.interfaces {
                    queue.push(iface.as_str());
                }
            }
        }
        out
    }

    fn direct_child_under(&self, desc: &str, anc: &str) -> Option<String> {
        let mut cur = desc;
        for _ in 0..64 {
            let parent = self.hubs.get(cur)?.super_name.as_deref()?;
            if parent == anc {
                return Some(cur.to_string());
            }
            if parent == cur {
                break;
            }
            cur = parent;
        }
        None
    }

    pub fn find_enum_constant_at(&self, heap_off: usize) -> Option<&(String, String, String)> {
        self.enum_const_by_heap_off.get(&heap_off)
    }

    pub(crate) fn system_stream_at(&self, heap_off: usize) -> Option<SystemStream> {
        self.system_streams.get(&heap_off).copied()
    }

    pub fn resolve_canonical_ref_owner(&self, owner: &str, offset: usize) -> String {
        let chain = self.exported_ancestor_chain(owner);
        let mut best = owner.to_string();
        for anc in &chain {
            if let Some(m) = self.hubs.get(anc)
                && m.has_reference_map
                && m.reference_offsets.contains(&offset)
            {
                best = anc.clone();
            }
        }
        best
    }

    pub fn to_public_accessible_type(&self, ty: &JavaType) -> JavaType {
        match ty {
            JavaType::Array(elem) => {
                if elem.is_reference() {
                    JavaType::Array(Box::new(self.to_public_accessible_type(elem)))
                } else {
                    ty.clone()
                }
            }
            JavaType::Object(cls) => JavaType::Object(self.walk_to_public_class(cls)),
            _ => ty.clone(),
        }
    }

    pub fn is_subtype_name(&self, c1: &str, c2: &str) -> bool {
        if c1 == c2 || c2 == "java/lang/Object" {
            return true;
        }
        if self.hubs.get(c2).is_some_and(|m| !m.is_interface) {
            let mut cur = Some(c1);
            let mut guard = 0usize;
            while let Some(c) = cur {
                guard += 1;
                if guard > 64 {
                    break;
                }
                if c == c2 {
                    return true;
                }
                cur = self.hubs.get(c).and_then(|m| m.super_name.as_deref());
            }
            return false;
        }
        let mut cur = Some(c1);
        let mut visited: HashSet<&str> = HashSet::new();
        let mut ifaces: Vec<&str> = Vec::new();
        while let Some(c) = cur {
            if !visited.insert(c) {
                break;
            }
            if c == c2 {
                return true;
            }
            if let Some(m) = self.hubs.get(c) {
                for iface in &m.interfaces {
                    ifaces.push(iface.as_str());
                }
                cur = m.super_name.as_deref();
            } else {
                break;
            }
        }
        let mut qi = 0;
        while qi < ifaces.len() {
            let iface = ifaces[qi];
            qi += 1;
            if !visited.insert(iface) {
                continue;
            }
            if iface == c2 {
                return true;
            }
            if let Some(m) = self.hubs.get(iface) {
                for parent in &m.interfaces {
                    ifaces.push(parent.as_str());
                }
            }
        }
        false
    }

    pub fn is_subtype(&self, sub: &JavaType, sup: &JavaType) -> bool {
        if sub == sup {
            return true;
        }
        if *sub == JavaType::Null && sup.is_reference() {
            return true;
        }
        if matches!(sup, JavaType::Object(s) if s == "java/lang/Object") && sub.is_reference() {
            return true;
        }
        match (sub, sup) {
            (JavaType::Array(a), JavaType::Array(b)) => {
                a == b || (a.is_reference() && b.is_reference() && self.is_subtype(a, b))
            }
            (JavaType::Object(c1), JavaType::Object(c2)) => self.is_subtype_name(c1, c2),
            _ => false,
        }
    }

    pub fn lca_type(&self, a: &JavaType, b: &JavaType) -> JavaType {
        let na = self.to_public_accessible_type(a);
        let nb = self.to_public_accessible_type(b);
        if na == nb {
            return na;
        }
        if na == JavaType::Null {
            return nb;
        }
        if nb == JavaType::Null {
            return na;
        }
        if self.is_subtype(&na, &nb) {
            return nb;
        }
        if self.is_subtype(&nb, &na) {
            return na;
        }
        match (&na, &nb) {
            (JavaType::Array(ea), JavaType::Array(eb)) => {
                if ea.is_reference() && eb.is_reference() {
                    JavaType::Array(Box::new(self.lca_type(ea, eb)))
                } else {
                    JavaType::Object("java/lang/Object".to_string())
                }
            }
            (JavaType::Object(ca), JavaType::Object(cb)) => {
                let mut anc_a: Vec<&str> = Vec::with_capacity(8);
                let mut cur = Some(ca.as_str());
                let mut guard = 0usize;
                while let Some(c) = cur {
                    guard += 1;
                    if guard > 64 || anc_a.contains(&c) {
                        break;
                    }
                    anc_a.push(c);
                    cur = self.hubs.get(c).and_then(|m| m.super_name.as_deref());
                }

                let mut cur_b = Some(cb.as_str());
                let mut guard_b = 0usize;
                while let Some(c) = cur_b {
                    guard_b += 1;
                    if guard_b > 64 {
                        break;
                    }
                    if anc_a.contains(&c) {
                        let pub_c = self.walk_to_public_class(c);
                        if pub_c != "java/lang/Object" {
                            return JavaType::Object(pub_c);
                        }
                        break;
                    }
                    cur_b = self.hubs.get(c).and_then(|m| m.super_name.as_deref());
                }

                for core_iface in [
                    "java/util/List",
                    "java/util/Set",
                    "java/util/Map",
                    "java/util/Collection",
                    "java/util/Iterator",
                    "java/lang/CharSequence",
                ] {
                    if self.is_subtype_name(ca, core_iface) && self.is_subtype_name(cb, core_iface)
                    {
                        return JavaType::Object(core_iface.to_string());
                    }
                }
                JavaType::Object("java/lang/Object".to_string())
            }
            _ => JavaType::Object("java/lang/Object".to_string()),
        }
    }

    fn exported_ancestor_chain(&self, start: &str) -> Vec<String> {
        let mut chain = Vec::new();
        let mut visited: HashSet<&str> = HashSet::new();
        let mut cur = Some(start);
        while let Some(c) = cur {
            if !visited.insert(c) {
                break;
            }
            let Some(m) = self.hubs.get(c) else {
                break;
            };
            if !m.is_exported || m.is_interface {
                break;
            }
            chain.push(c.to_string());
            cur = m.super_name.as_deref();
        }
        chain
    }

    fn walk_to_public_class(&self, cls: &str) -> String {
        if let Some(cached) = self.public_class_cache.get(cls) {
            return cached.clone();
        }
        let mut cur = cls;
        let mut guard = 0usize;
        while guard < 64 {
            guard += 1;
            if cur == "java/lang/Object" {
                return "java/lang/Object".to_string();
            }
            if self.is_class_publicly_accessible(cur) {
                return cur.to_string();
            }
            if let Some(m) = self.hubs.get(cur)
                && let Some(ref sup) = m.super_name
            {
                cur = sup.as_str();
                continue;
            }
            return "java/lang/Object".to_string();
        }
        "java/lang/Object".to_string()
    }

    fn is_class_publicly_accessible(&self, cls: &str) -> bool {
        if let Some(m) = self.hubs.get(cls) {
            if m.is_exported {
                return true;
            }
            if cls.contains("$$Lambda") || cls.contains("$Proxy") {
                return false;
            }
            let is_std_pkg = cls.starts_with("java/")
                || cls.starts_with("javax/")
                || cls.starts_with("org/w3c/")
                || cls.starts_with("org/xml/");
            if !is_std_pkg || !m.is_public {
                return false;
            }
            if let Some((outer, _)) = cls.split_once('$') {
                if let Some(om) = self.hubs.get(outer) {
                    return om.is_public;
                }
                return false;
            }
            return true;
        }
        cls == "java/lang/Object"
            || cls == "java/lang/String"
            || cls == "java/lang/Throwable"
            || cls == "java/lang/Class"
            || cls.starts_with("java/lang/")
            || cls.starts_with("java/util/")
            || cls.starts_with("java/io/")
    }

    fn get_reflected_field(&self, owner: &str, offset: usize) -> Option<&(String, JavaType, u32)> {
        self.hubs
            .get(owner)
            .and_then(|m| m.reflected_instance_fields.get(&offset))
    }

    fn svm_type_name_to_java_type(name: &str) -> JavaType {
        match name {
            "boolean" => JavaType::Boolean,
            "byte" => JavaType::Byte,
            "char" => JavaType::Char,
            "short" => JavaType::Short,
            "int" => JavaType::Int,
            "long" => JavaType::Long,
            "float" => JavaType::Float,
            "double" => JavaType::Double,
            "void" => JavaType::Void,
            s if s.starts_with('[') => JavaType::from_descriptor(&s.replace('.', "/")),
            s => JavaType::Object(sanitize_internal_name(s)),
        }
    }

    fn is_valid_java_field_name(name: &str) -> bool {
        let mut chars = name.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
            return false;
        }
        chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
    }
}

#[derive(Default)]
struct FieldConstraints {
    heap_ref_types: Vec<JavaType>,
    write_ref_types: Vec<JavaType>,
    has_untyped_obj_write: bool,
    mandatory_read_types: Vec<JavaType>,
    cast_read_types: Vec<JavaType>,
    heap_non_bool_byte: bool,
}

pub struct FieldResolvePass;

// Index into the field table and whether the value passed through a checkcast.
type FieldSource = (u32, bool);

#[derive(Debug, Clone, PartialEq, Eq)]
enum LocalRefTy {
    NonRef,
    Null,
    Ref(Rc<JavaType>),
}

impl FieldResolvePass {
    pub fn run(
        classes: &mut [JirClass],
        meta: Option<&SvmMetadata>,
        skeleton: &FieldSkeleton,
        prim_evidence: &HashMap<(String, usize), FieldPrimEvidence>,
    ) -> FieldResolveStats {
        Self::resolve(classes, meta, skeleton, prim_evidence, true)
    }

    // Read the current constraints without changing declarations or
    // rewriting any methods. Only the first round has independent evidence.
    pub(crate) fn preview_references(
        classes: &mut [JirClass],
        meta: &SvmMetadata,
        skeleton: &FieldSkeleton,
    ) -> FieldResolveStats {
        Self::resolve(classes, Some(meta), skeleton, &HashMap::new(), false)
    }

    fn resolve(
        classes: &mut [JirClass],
        meta: Option<&SvmMetadata>,
        skeleton: &FieldSkeleton,
        prim_evidence: &HashMap<(String, usize), FieldPrimEvidence>,
        apply: bool,
    ) -> FieldResolveStats {
        let mut stats = FieldResolveStats::default();
        if classes.is_empty() {
            return stats;
        }

        let mut raw_fields: BTreeMap<(String, usize), FieldSpec> = BTreeMap::new();
        let mut owner_name_to_off: HashMap<(String, String), usize> = HashMap::new();
        let mut exported_non_iface: HashSet<String> = HashSet::new();

        for cls in classes.iter() {
            let cname = cls.get_internal_name().to_string();
            if (cls.get_access_flags() & 0x0200) == 0 {
                exported_non_iface.insert(cname.clone());
            }
            for f in cls.get_fields() {
                if !f.is_static() {
                    raw_fields.insert((cname.clone(), f.get_svm_offset()), f.clone());
                    owner_name_to_off.insert(
                        (cname.clone(), f.get_name().to_string()),
                        f.get_svm_offset(),
                    );
                }
            }
        }
        if raw_fields.is_empty() {
            return stats;
        }

        let mut heap_obs_by_cls: HashMap<(String, usize), (Vec<JavaType>, bool)> = HashMap::new();
        if skeleton.has_sampled_heap_obs {
            for ((cname, f_off), val) in &skeleton.sampled_heap_obs {
                if exported_non_iface.contains(cname) {
                    heap_obs_by_cls.insert((cname.clone(), *f_off), val.clone());
                }
            }
        } else if let Some(m) = meta {
            let mut target_hub_offsets: HashSet<usize> = HashSet::new();
            let mut hub_off_to_internal: HashMap<usize, String> = HashMap::new();
            for hub in m.get_hubs() {
                if hub.is_primitive() || hub.is_array() {
                    continue;
                }
                let internal = sanitize_internal_name(hub.get_name());
                if exported_non_iface.contains(&internal) {
                    target_hub_offsets.insert(hub.get_heap_offset());
                    hub_off_to_internal.insert(hub.get_heap_offset(), internal);
                }
            }
            let raw_obs = m.sample_heap_instance_fields(&target_hub_offsets);
            for ((h_off, f_off), obs) in raw_obs {
                if let Some(cname) = hub_off_to_internal.get(&h_off) {
                    let types: Vec<JavaType> = obs
                        .get_ref_class_names()
                        .iter()
                        .map(|n| {
                            let raw_ty = FieldSkeleton::svm_type_name_to_java_type(n);
                            skeleton.to_public_accessible_type(&raw_ty)
                        })
                        .collect();
                    heap_obs_by_cls
                        .insert((cname.clone(), f_off), (types, obs.has_non_bool_byte()));
                }
            }
        }

        let mut is_ref_map: HashMap<(String, usize), bool> = HashMap::new();
        for ((owner, off), spec) in &raw_fields {
            let is_ref = skeleton
                .is_known_reference_offset(owner, *off)
                .unwrap_or_else(|| spec.get_java_type().is_reference());
            is_ref_map.insert((owner.clone(), *off), is_ref);
        }

        let mut canonical_owner_map: HashMap<(String, usize), String> = HashMap::new();
        let mut prim_by_abstract_anc: HashMap<(String, usize), (HashSet<String>, Vec<JavaType>)> =
            HashMap::new();
        for ((owner, off), spec) in &raw_fields {
            if !is_ref_map[&(owner.clone(), *off)] {
                for anc in skeleton.exported_ancestor_chain(owner).into_iter().skip(1) {
                    if let Some(m) = skeleton.hubs.get(&anc)
                        && m.instance_size.is_none()
                        && !m.is_interface
                        && !m.reference_offsets.contains(off)
                        && let Some(direct_child) = skeleton.direct_child_under(owner, &anc)
                    {
                        let entry = prim_by_abstract_anc.entry((anc, *off)).or_default();
                        entry.0.insert(direct_child);
                        entry.1.push(spec.get_java_type().clone());
                    }
                }
            }
        }
        let mut hoistable_abstract_prims: HashSet<(String, usize)> = HashSet::new();
        for ((anc, off), (direct_children, types)) in &prim_by_abstract_anc {
            if direct_children.len() < 2 || types.is_empty() {
                continue;
            }
            let first_ty = &types[0];
            if !types.iter().all(|t| t == first_ty) {
                continue;
            }
            let mut blocked = false;
            for dname in skeleton.collect_descendants(anc) {
                if let Some(dm) = skeleton.hubs.get(dname) {
                    if dm.reference_offsets.contains(off)
                        || is_ref_map
                            .get(&(dname.to_string(), *off))
                            .copied()
                            .unwrap_or(false)
                    {
                        blocked = true;
                        break;
                    }
                    if let Some(sz) = dm.instance_size
                        && (sz as usize) <= *off
                    {
                        blocked = true;
                        break;
                    }
                }
            }
            if !blocked {
                hoistable_abstract_prims.insert((anc.clone(), *off));
            }
        }

        for (owner, off) in raw_fields.keys() {
            let is_ref = is_ref_map[&(owner.clone(), *off)];
            let mut canon = if is_ref {
                let mut best = skeleton.resolve_canonical_ref_owner(owner, *off);
                if best == *owner {
                    for anc in skeleton.exported_ancestor_chain(owner).into_iter().skip(1) {
                        if raw_fields.contains_key(&(anc.clone(), *off))
                            && is_ref_map
                                .get(&(anc.clone(), *off))
                                .copied()
                                .unwrap_or(false)
                        {
                            best = anc;
                        }
                    }
                }
                best
            } else {
                let mut best = owner.clone();
                for anc in skeleton.exported_ancestor_chain(owner).into_iter().skip(1) {
                    let anc_has_ref = skeleton
                        .is_known_reference_offset(&anc, *off)
                        .unwrap_or(false);
                    if anc_has_ref {
                        continue;
                    }
                    let anc_declares_prim = raw_fields
                        .get(&(anc.clone(), *off))
                        .is_some_and(|s| !s.get_java_type().is_reference())
                        || skeleton
                            .get_reflected_field(&anc, *off)
                            .is_some_and(|(_, t, _)| !t.is_reference())
                        || hoistable_abstract_prims.contains(&(anc.clone(), *off));
                    if anc_declares_prim {
                        best = anc;
                    }
                }
                best
            };
            if let Some((top_app, jdk_sz)) = skeleton.get_nearest_jdk_super_boundary(owner)
                && *off < jdk_sz
                && exported_non_iface.contains(&top_app)
            {
                canon = top_app;
            }
            if canon != *owner {
                stats.fields_hoisted_to_super += 1;
            }
            canonical_owner_map.insert((owner.clone(), *off), canon);
        }

        let mut canonical_fields: BTreeMap<(String, usize), (FieldSpec, bool)> = BTreeMap::new();
        let mut merged_prim: HashMap<(String, usize), FieldPrimEvidence> = HashMap::new();
        let mut constraints: HashMap<(String, usize), FieldConstraints> = HashMap::new();

        for ((owner, off), spec) in &raw_fields {
            let canon = canonical_owner_map[&(owner.clone(), *off)].clone();
            let is_ref = is_ref_map[&(owner.clone(), *off)];
            let key = (canon.clone(), *off);

            canonical_fields
                .entry(key.clone())
                .and_modify(|(existing, ex_ref)| {
                    if !*ex_ref && is_ref {
                        *ex_ref = true;
                        *existing = FieldSpec::new(
                            existing.get_name().to_string(),
                            JavaType::Object("java/lang/Object".to_string()),
                            false,
                            0x0001,
                            *off,
                            None,
                        );
                    }
                })
                .or_insert_with(|| {
                    let init_ty = if is_ref && !spec.get_java_type().is_reference() {
                        JavaType::Object("java/lang/Object".to_string())
                    } else {
                        spec.get_java_type().clone()
                    };
                    (
                        FieldSpec::new(
                            spec.get_name().to_string(),
                            init_ty,
                            false,
                            0x0001,
                            *off,
                            None,
                        ),
                        is_ref,
                    )
                });

            if let Some(ev) = prim_evidence.get(&(owner.clone(), *off)) {
                merged_prim.entry(key.clone()).or_default().merge(ev);
            }
        }

        for ((obs_cls, off), (ref_types, non_bool_byte)) in &heap_obs_by_cls {
            let chain = skeleton.exported_ancestor_chain(obs_cls);
            for anc in chain {
                let key = (anc, *off);
                if canonical_fields.contains_key(&key) {
                    let c = constraints.entry(key).or_default();
                    for rt in ref_types {
                        c.heap_ref_types.push(rt.clone());
                    }
                    if *non_bool_byte {
                        c.heap_non_bool_byte = true;
                    }
                }
            }
        }

        let mut field_lookup: HashMap<(String, String), (String, usize)> = HashMap::new();
        for ((owner, fname), off) in &owner_name_to_off {
            if let Some(canon) = canonical_owner_map.get(&(owner.clone(), *off)) {
                field_lookup.insert((owner.clone(), fname.clone()), (canon.clone(), *off));
            }
        }
        for ((canon, off), (spec, _)) in &canonical_fields {
            field_lookup.insert(
                (canon.clone(), spec.get_name().to_string()),
                (canon.clone(), *off),
            );
        }

        let mut resolved_specs: BTreeMap<(String, usize), FieldSpec> = BTreeMap::new();
        let mut active_lookup = field_lookup;
        let base_constraints = constraints;

        for round in 0..4 {
            let mut round_constraints: HashMap<(String, usize), FieldConstraints> = HashMap::new();
            for (k, c) in &base_constraints {
                round_constraints.insert(
                    k.clone(),
                    FieldConstraints {
                        heap_ref_types: c.heap_ref_types.clone(),
                        write_ref_types: Vec::new(),
                        has_untyped_obj_write: false,
                        mandatory_read_types: Vec::new(),
                        cast_read_types: Vec::new(),
                        heap_non_bool_byte: c.heap_non_bool_byte,
                    },
                );
            }
            let mut field_keys: Vec<(String, usize)> = Vec::with_capacity(canonical_fields.len());
            let mut key_to_id: HashMap<(String, usize), u32> =
                HashMap::with_capacity(canonical_fields.len());
            let mut active_lookup_id: HashMap<(String, String), u32> =
                HashMap::with_capacity(active_lookup.len());
            for (lookup_k, canon_k) in &active_lookup {
                let fid = *key_to_id.entry(canon_k.clone()).or_insert_with(|| {
                    let id = field_keys.len() as u32;
                    field_keys.push(canon_k.clone());
                    id
                });
                active_lookup_id.insert(lookup_k.clone(), fid);
            }

            let all_methods: Vec<&JirMethod> = classes
                .iter()
                .flat_map(|cls| cls.get_methods().iter())
                .collect();
            let per_method_cons = ParallelRunner::par_map_lpt(
                &all_methods,
                |m| m.get_blocks().len(),
                |_, &method| {
                    let mut local_cons: HashMap<u32, FieldConstraints> = HashMap::new();
                    Self::collect_method_constraints(
                        method,
                        &active_lookup_id,
                        skeleton,
                        &mut local_cons,
                    );
                    local_cons
                },
            );
            for local_cons in per_method_cons {
                for (fid, lc) in local_cons {
                    let entry = round_constraints
                        .entry(field_keys[fid as usize].clone())
                        .or_default();
                    entry.write_ref_types.extend(lc.write_ref_types);
                    entry.has_untyped_obj_write |= lc.has_untyped_obj_write;
                    entry.mandatory_read_types.extend(lc.mandatory_read_types);
                    entry.cast_read_types.extend(lc.cast_read_types);
                }
            }

            let mut used_names_by_cls: HashMap<String, HashSet<String>> = HashMap::new();
            for cls in classes.iter() {
                let set = used_names_by_cls
                    .entry(cls.get_internal_name().to_string())
                    .or_default();
                for f in cls.get_fields() {
                    if f.is_static() {
                        set.insert(f.get_name().to_string());
                    }
                }
            }

            let mut next_specs: BTreeMap<(String, usize), FieldSpec> = BTreeMap::new();
            let mut changed_types = false;
            for ((canon, off), (orig_spec, is_ref)) in &canonical_fields {
                let key = (canon.clone(), *off);
                let mut final_name = orig_spec.get_name().to_string();
                let mut final_ty = orig_spec.get_java_type().clone();
                let mut applied_reflection = false;

                if let Some((rname, rty, _rmods)) = skeleton.get_reflected_field(canon, *off) {
                    let rty_pub = skeleton.to_public_accessible_type(rty);
                    if rty_pub.is_reference() == *is_ref
                        && FieldSkeleton::is_valid_java_field_name(rname)
                    {
                        let used = used_names_by_cls.entry(canon.clone()).or_default();
                        if used.insert(rname.clone()) {
                            final_name = rname.clone();
                        }
                        final_ty = rty_pub;
                        applied_reflection = true;
                        if round == 0 {
                            stats.reflected_fields_applied += 1;
                        }
                    }
                }

                if !applied_reflection {
                    if *is_ref {
                        let solved = Self::solve_ref_field_type(
                            round_constraints.get(&key),
                            skeleton,
                            &final_ty,
                        );
                        if round == 0
                            && solved != JavaType::Object("java/lang/Object".to_string())
                            && solved != final_ty
                        {
                            stats.ref_fields_refined += 1;
                        } else if round > 0
                            && let Some(prev) = resolved_specs.get(&key)
                            && *prev.get_java_type() != solved
                        {
                            stats.ref_fields_refined += 1;
                        }
                        final_ty = solved;
                    } else {
                        let heap_nb = round_constraints
                            .get(&key)
                            .is_some_and(|c| c.heap_non_bool_byte);
                        let solved = merged_prim
                            .get(&key)
                            .map(|ev| ev.resolve_primitive_type(&final_ty, heap_nb))
                            .unwrap_or_else(|| final_ty.clone());
                        if round == 0 && solved != final_ty {
                            stats.prim_fields_refined += 1;
                        }
                        final_ty = solved;
                    }
                    used_names_by_cls
                        .entry(canon.clone())
                        .or_default()
                        .insert(final_name.clone());
                }

                if let Some(prev) = resolved_specs.get(&key) {
                    if *prev.get_java_type() != final_ty {
                        changed_types = true;
                    }
                } else if final_ty != *orig_spec.get_java_type()
                    || final_name != orig_spec.get_name()
                    || stats.fields_hoisted_to_super > 0
                {
                    changed_types = true;
                }
                next_specs.insert(
                    key,
                    FieldSpec::new(final_name, final_ty, false, 0x0001, *off, None),
                );
            }

            resolved_specs = next_specs;
            if !apply {
                break;
            }
            let all_methods_mut: Vec<&mut JirMethod> = classes
                .iter_mut()
                .flat_map(|cls| cls.get_methods_mut().iter_mut())
                .collect();
            let rewritten_counts = ParallelRunner::par_for_each_mut_lpt(
                all_methods_mut,
                |m| m.get_blocks().len(),
                |method| Self::rewrite_method_fields(method, &active_lookup, &resolved_specs),
            );
            for cnt in rewritten_counts {
                stats.field_accesses_rewritten += cnt;
            }

            active_lookup.clear();
            for ((canon, off), spec) in &resolved_specs {
                active_lookup.insert(
                    (canon.clone(), spec.get_name().to_string()),
                    (canon.clone(), *off),
                );
            }
            if !changed_types {
                break;
            }
        }

        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        for ((owner, off), spec) in &resolved_specs {
            let ty = spec.get_java_type();
            if ty.is_reference() && *ty != JavaType::Null && *ty != obj_ty {
                stats.resolved_ref_fields.insert(
                    (owner.clone(), *off),
                    (spec.get_name().to_string(), ty.clone()),
                );
            }
        }

        if !apply {
            return stats;
        }
        let mut resolved_by_owner: HashMap<&str, Vec<&FieldSpec>> = HashMap::new();
        for ((owner, _), spec) in &resolved_specs {
            resolved_by_owner
                .entry(owner.as_str())
                .or_default()
                .push(spec);
        }

        for cls in classes.iter_mut() {
            let cname = cls.get_internal_name().to_string();
            let mut new_fields: Vec<FieldSpec> = cls
                .get_fields()
                .iter()
                .filter(|f| f.is_static())
                .cloned()
                .collect();
            if let Some(specs) = resolved_by_owner.get(cname.as_str()) {
                for spec in specs {
                    new_fields.push((*spec).clone());
                }
            }
            *cls.get_fields_mut() = new_fields;
        }

        stats
    }

    fn solve_ref_field_type(
        cons_opt: Option<&FieldConstraints>,
        skeleton: &FieldSkeleton,
        fallback: &JavaType,
    ) -> JavaType {
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        let Some(cons) = cons_opt else {
            return if fallback.is_reference() {
                skeleton.to_public_accessible_type(fallback)
            } else {
                obj_ty
            };
        };

        let mut concrete_writes: Vec<JavaType> = Vec::new();
        for t in cons
            .heap_ref_types
            .iter()
            .chain(cons.write_ref_types.iter())
        {
            let pub_t = skeleton.to_public_accessible_type(t);
            if pub_t.is_reference() && pub_t != JavaType::Null && pub_t != obj_ty {
                concrete_writes.push(pub_t);
            }
        }

        let mut mandatory_reads: Vec<JavaType> = Vec::new();
        for t in &cons.mandatory_read_types {
            let pub_t = skeleton.to_public_accessible_type(t);
            if pub_t.is_reference() && pub_t != JavaType::Null && pub_t != obj_ty {
                mandatory_reads.push(pub_t);
            }
        }

        let mut all_reads: Vec<JavaType> = mandatory_reads.clone();
        for t in &cons.cast_read_types {
            let pub_t = skeleton.to_public_accessible_type(t);
            if pub_t.is_reference() && pub_t != JavaType::Null && pub_t != obj_ty {
                all_reads.push(pub_t);
            }
        }

        if !concrete_writes.is_empty() {
            let mut w_lca = concrete_writes[0].clone();
            for t in &concrete_writes[1..] {
                w_lca = skeleton.lca_type(&w_lca, t);
            }
            if w_lca == obj_ty {
                return obj_ty;
            }
            if cons.has_untyped_obj_write {
                for r in &all_reads {
                    if !skeleton.is_subtype(&w_lca, r) && !skeleton.is_subtype(r, &w_lca) {
                        w_lca = skeleton.lca_type(&w_lca, r);
                        if w_lca == obj_ty {
                            return obj_ty;
                        }
                    }
                }
            }
            return w_lca;
        }

        if !mandatory_reads.is_empty() {
            let mut r_lca = mandatory_reads[0].clone();
            for t in &mandatory_reads[1..] {
                r_lca = skeleton.lca_type(&r_lca, t);
            }
            if r_lca != obj_ty {
                for r in &cons.cast_read_types {
                    let pub_r = skeleton.to_public_accessible_type(r);
                    if pub_r != obj_ty
                        && !skeleton.is_subtype(&r_lca, &pub_r)
                        && !skeleton.is_subtype(&pub_r, &r_lca)
                    {
                        return obj_ty;
                    }
                }
                return r_lca;
            }
        }

        if !cons.has_untyped_obj_write && !all_reads.is_empty() {
            let mut r_lca = all_reads[0].clone();
            for t in &all_reads[1..] {
                r_lca = skeleton.lca_type(&r_lca, t);
            }
            return r_lca;
        }

        obj_ty
    }

    fn collect_method_constraints(
        method: &JirMethod,
        field_lookup: &HashMap<(String, String), u32>,
        skeleton: &FieldSkeleton,
        constraints: &mut HashMap<u32, FieldConstraints>,
    ) {
        let blocks = method.get_blocks();
        let n = blocks.len();
        if n == 0 {
            return;
        }
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        let ret_ty = method.get_signature().get_return_type();

        let num_locals = method
            .get_locals()
            .iter()
            .map(|l| l.get_id().0 as usize + 1)
            .max()
            .unwrap_or(0);

        let bid_to_idx: HashMap<u32, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id().0, i))
            .collect();
        let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, blk) in blocks.iter().enumerate() {
            let mut targets = Vec::new();
            match blk.get_terminator() {
                JirTerminator::Goto(t) => targets.push(t.0),
                JirTerminator::CondBranch {
                    true_target,
                    false_target,
                    ..
                } => {
                    targets.push(true_target.0);
                    targets.push(false_target.0);
                }
                JirTerminator::TableSwitch {
                    targets: ts,
                    default_target,
                    ..
                } => {
                    for t in ts {
                        targets.push(t.0);
                    }
                    targets.push(default_target.0);
                }
                JirTerminator::LookupSwitch {
                    cases,
                    default_target,
                    ..
                } => {
                    for (_, t) in cases {
                        targets.push(t.0);
                    }
                    targets.push(default_target.0);
                }
                _ => {}
            }
            for t in targets {
                if let Some(&ti) = bid_to_idx.get(&t)
                    && !succs[i].contains(&ti)
                {
                    succs[i].push(ti);
                }
            }
        }

        let mut catch_types: HashMap<u32, Rc<JavaType>> = HashMap::new();
        for h in method.get_exception_handlers() {
            let h_bid = h.get_handler_block().0;
            let cty = match h.get_catch_type() {
                Some(cls) => JavaType::Object(cls.to_string()),
                None => JavaType::Object("java/lang/Throwable".to_string()),
            };
            catch_types
                .entry(h_bid)
                .and_modify(|existing| {
                    if **existing != cty {
                        *existing = Rc::new(skeleton.lca_type(existing, &cty));
                    }
                })
                .or_insert_with(|| Rc::new(cty));
        }

        let mut entry_types: Vec<LocalRefTy> = vec![LocalRefTy::NonRef; num_locals];
        for loc in method.get_locals() {
            let idx = loc.get_id().0 as usize;
            if loc.is_param() {
                if loc.get_java_type().is_reference() {
                    entry_types[idx] = LocalRefTy::Ref(Rc::new(loc.get_java_type().clone()));
                }
            } else if loc.get_java_type().is_reference() {
                entry_types[idx] = LocalRefTy::Null;
            }
        }

        let mut visited_rpo = vec![false; n];
        let mut rpo = Vec::with_capacity(n);
        if n > 0 {
            let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
            visited_rpo[0] = true;
            while let Some((u, ci)) = stack.pop() {
                if ci < succs[u].len() {
                    stack.push((u, ci + 1));
                    let v = succs[u][ci];
                    if !visited_rpo[v] {
                        visited_rpo[v] = true;
                        stack.push((v, 0));
                    }
                } else {
                    rpo.push(u);
                }
            }
            rpo.reverse();
            for (i, visited) in visited_rpo.iter().enumerate() {
                if !visited {
                    rpo.push(i);
                }
            }
        }

        let mut block_in: Vec<Option<Vec<Option<FieldSource>>>> = vec![None; n];
        let mut block_type_in: Vec<Option<Vec<LocalRefTy>>> = vec![None; n];
        let mut dirty = vec![false; n];
        block_in[0] = Some(vec![None; num_locals]);
        block_type_in[0] = Some(entry_types);
        dirty[0] = true;
        for (bi, blk) in blocks.iter().enumerate().skip(1) {
            if blk.get_exception_catch_local().is_some() {
                block_in[bi] = Some(vec![None; num_locals]);
                block_type_in[bi] = Some(vec![LocalRefTy::NonRef; num_locals]);
                dirty[bi] = true;
            }
        }

        let thr_rc = Rc::new(JavaType::Object("java/lang/Throwable".to_string()));
        let str_rc = Rc::new(JavaType::Object("java/lang/String".to_string()));

        for _ in 0..12 {
            let mut any_changed = false;
            for &i in &rpo {
                if !dirty[i] {
                    continue;
                }
                dirty[i] = false;
                let (Some(mut cur), Some(mut cur_ty)) =
                    (block_in[i].clone(), block_type_in[i].clone())
                else {
                    continue;
                };
                if let Some(cid) = blocks[i].get_exception_catch_local() {
                    let cidx = cid.0 as usize;
                    if cidx < cur.len() {
                        cur[cidx] = None;
                        let cty = catch_types
                            .get(&blocks[i].get_id().0)
                            .cloned()
                            .unwrap_or_else(|| Rc::clone(&thr_rc));
                        cur_ty[cidx] = LocalRefTy::Ref(cty);
                    }
                }
                for stmt in blocks[i].get_stmts() {
                    Self::step_local_state(
                        stmt,
                        &mut cur,
                        &mut cur_ty,
                        field_lookup,
                        skeleton,
                        &str_rc,
                    );
                }

                for &si in &succs[i] {
                    let mut succ_changed = false;
                    match &mut block_in[si] {
                        None => {
                            block_in[si] = Some(cur.clone());
                            succ_changed = true;
                        }
                        Some(existing) => {
                            for slot in 0..existing.len() {
                                if let Some((efk, eg)) = existing[slot] {
                                    match cur[slot] {
                                        Some((cfk, cg)) if cfk == efk => {
                                            if !eg && cg {
                                                existing[slot] = Some((efk, true));
                                                succ_changed = true;
                                            }
                                        }
                                        _ => {
                                            existing[slot] = None;
                                            succ_changed = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    match &mut block_type_in[si] {
                        None => {
                            block_type_in[si] = Some(cur_ty.clone());
                            succ_changed = true;
                        }
                        Some(existing) => {
                            for slot in 0..existing.len() {
                                let merged = match (&existing[slot], &cur_ty[slot]) {
                                    (LocalRefTy::NonRef, _) => continue,
                                    (_, LocalRefTy::NonRef) => Some(LocalRefTy::NonRef),
                                    (LocalRefTy::Null, LocalRefTy::Null) => None,
                                    (LocalRefTy::Null, LocalRefTy::Ref(r)) => {
                                        Some(LocalRefTy::Ref(Rc::clone(r)))
                                    }
                                    (LocalRefTy::Ref(_), LocalRefTy::Null) => None,
                                    (LocalRefTy::Ref(a), LocalRefTy::Ref(b)) => {
                                        if Rc::ptr_eq(a, b) || **a == **b {
                                            None
                                        } else {
                                            let lca = skeleton.lca_type(a, b);
                                            if lca == **a {
                                                None
                                            } else {
                                                Some(LocalRefTy::Ref(Rc::new(lca)))
                                            }
                                        }
                                    }
                                };
                                if let Some(m) = merged {
                                    existing[slot] = m;
                                    succ_changed = true;
                                }
                            }
                        }
                    }
                    if succ_changed {
                        dirty[si] = true;
                        any_changed = true;
                    }
                }
            }
            if !any_changed {
                break;
            }
        }

        for (bi, blk) in blocks.iter().enumerate() {
            let mut local_source = block_in[bi]
                .take()
                .unwrap_or_else(|| vec![None; num_locals]);
            let mut local_type = block_type_in[bi]
                .take()
                .unwrap_or_else(|| vec![LocalRefTy::NonRef; num_locals]);
            if let Some(cid) = blk.get_exception_catch_local() {
                let cidx = cid.0 as usize;
                if cidx < local_source.len() {
                    local_source[cidx] = None;
                    let cty = catch_types
                        .get(&blk.get_id().0)
                        .cloned()
                        .unwrap_or_else(|| Rc::clone(&thr_rc));
                    local_type[cidx] = LocalRefTy::Ref(cty);
                }
            }
            for stmt in blk.get_stmts() {
                match stmt {
                    JirStmt::Assign { expr, .. } => {
                        Self::collect_expr_constraints(
                            expr,
                            &local_source,
                            field_lookup,
                            skeleton,
                            constraints,
                        );
                    }
                    JirStmt::StoreStatic { value, desc, .. } => {
                        Self::collect_expr_constraints(
                            value,
                            &local_source,
                            field_lookup,
                            skeleton,
                            constraints,
                        );
                        let target_ty = JavaType::from_descriptor(desc);
                        if target_ty.is_reference()
                            && target_ty != obj_ty
                            && let Some((fk, guarded)) =
                                Self::resolve_expr_field_source(value, &local_source, field_lookup)
                        {
                            Self::record_read_constraint(constraints, fk, target_ty, guarded);
                        }
                    }
                    JirStmt::StoreField {
                        object,
                        owner,
                        name,
                        value,
                        ..
                    } => {
                        Self::collect_expr_constraints(
                            object,
                            &local_source,
                            field_lookup,
                            skeleton,
                            constraints,
                        );
                        Self::collect_expr_constraints(
                            value,
                            &local_source,
                            field_lookup,
                            skeleton,
                            constraints,
                        );
                        if !owner.starts_with('[')
                            && owner != "java/lang/Object"
                            && let Some((fk, guarded)) =
                                Self::resolve_expr_field_source(object, &local_source, field_lookup)
                        {
                            Self::record_read_constraint(
                                constraints,
                                fk,
                                JavaType::Object(owner.clone()),
                                guarded,
                            );
                        }
                        if let Some(&fk) = field_lookup.get(&(owner.clone(), name.clone())) {
                            let vty = Self::infer_expr_type(value, &local_type, skeleton);
                            if vty.is_reference() && vty != JavaType::Null {
                                let is_self_copy = Self::resolve_expr_field_source(
                                    value,
                                    &local_source,
                                    field_lookup,
                                )
                                .is_some_and(|(sfk, _)| sfk == fk);
                                if !is_self_copy {
                                    let c = constraints.entry(fk).or_default();
                                    if vty == obj_ty || vty == JavaType::Unknown {
                                        c.has_untyped_obj_write = true;
                                    } else {
                                        c.write_ref_types
                                            .push(skeleton.to_public_accessible_type(&vty));
                                    }
                                }
                            }
                        }
                    }
                    JirStmt::StoreArray {
                        array,
                        index,
                        elem_type,
                        value,
                    } => {
                        Self::collect_expr_constraints(
                            array,
                            &local_source,
                            field_lookup,
                            skeleton,
                            constraints,
                        );
                        Self::collect_expr_constraints(
                            index,
                            &local_source,
                            field_lookup,
                            skeleton,
                            constraints,
                        );
                        Self::collect_expr_constraints(
                            value,
                            &local_source,
                            field_lookup,
                            skeleton,
                            constraints,
                        );
                        if let Some((fk, guarded)) =
                            Self::resolve_expr_field_source(array, &local_source, field_lookup)
                        {
                            Self::record_read_constraint(
                                constraints,
                                fk,
                                JavaType::Array(Box::new(elem_type.clone())),
                                guarded,
                            );
                        }
                        if elem_type.is_reference()
                            && *elem_type != obj_ty
                            && let Some((fk, guarded)) =
                                Self::resolve_expr_field_source(value, &local_source, field_lookup)
                        {
                            Self::record_read_constraint(
                                constraints,
                                fk,
                                elem_type.clone(),
                                guarded,
                            );
                        }
                    }
                    JirStmt::Invoke {
                        kind,
                        owner,
                        desc,
                        args,
                        ..
                    } => {
                        for a in args {
                            Self::collect_expr_constraints(
                                a,
                                &local_source,
                                field_lookup,
                                skeleton,
                                constraints,
                            );
                        }
                        let is_static = kind.is_static();
                        if !is_static
                            && owner != "java/lang/Object"
                            && !owner.starts_with('[')
                            && let Some(recv) = args.first()
                            && let Some((fk, guarded)) =
                                Self::resolve_expr_field_source(recv, &local_source, field_lookup)
                        {
                            Self::record_read_constraint(
                                constraints,
                                fk,
                                JavaType::Object(owner.clone()),
                                guarded,
                            );
                        }
                        let params = Self::parse_descriptor_params(desc);
                        let arg_off = usize::from(!is_static);
                        for (pi, pty) in params.into_iter().enumerate() {
                            if pty.is_reference()
                                && pty != obj_ty
                                && let Some(arg) = args.get(pi + arg_off)
                                && let Some((fk, guarded)) = Self::resolve_expr_field_source(
                                    arg,
                                    &local_source,
                                    field_lookup,
                                )
                            {
                                Self::record_read_constraint(constraints, fk, pty, guarded);
                            }
                        }
                    }
                    JirStmt::NewInstance { desc, args, .. } => {
                        for a in args {
                            Self::collect_expr_constraints(
                                a,
                                &local_source,
                                field_lookup,
                                skeleton,
                                constraints,
                            );
                        }
                        let params = Self::parse_descriptor_params(desc);
                        for (pi, pty) in params.into_iter().enumerate() {
                            if pty.is_reference()
                                && pty != obj_ty
                                && let Some(arg) = args.get(pi)
                                && let Some((fk, guarded)) = Self::resolve_expr_field_source(
                                    arg,
                                    &local_source,
                                    field_lookup,
                                )
                            {
                                Self::record_read_constraint(constraints, fk, pty, guarded);
                            }
                        }
                    }
                    JirStmt::StringConcat { args, .. } => {
                        for a in args {
                            Self::collect_expr_constraints(
                                a,
                                &local_source,
                                field_lookup,
                                skeleton,
                                constraints,
                            );
                        }
                    }
                    JirStmt::DiagnosticStub { .. } => {}
                }
                Self::step_local_state(
                    stmt,
                    &mut local_source,
                    &mut local_type,
                    field_lookup,
                    skeleton,
                    &str_rc,
                );
            }

            match blk.get_terminator() {
                JirTerminator::CondBranch { lhs, rhs, .. } => {
                    Self::collect_expr_constraints(
                        lhs,
                        &local_source,
                        field_lookup,
                        skeleton,
                        constraints,
                    );
                    Self::collect_expr_constraints(
                        rhs,
                        &local_source,
                        field_lookup,
                        skeleton,
                        constraints,
                    );
                }
                JirTerminator::Return(Some(e)) => {
                    Self::collect_expr_constraints(
                        e,
                        &local_source,
                        field_lookup,
                        skeleton,
                        constraints,
                    );
                    if ret_ty.is_reference()
                        && *ret_ty != obj_ty
                        && let Some((fk, guarded)) =
                            Self::resolve_expr_field_source(e, &local_source, field_lookup)
                    {
                        Self::record_read_constraint(constraints, fk, ret_ty.clone(), guarded);
                    }
                }
                JirTerminator::Rethrow(e) => {
                    Self::collect_expr_constraints(
                        e,
                        &local_source,
                        field_lookup,
                        skeleton,
                        constraints,
                    );
                    if let Some((fk, guarded)) =
                        Self::resolve_expr_field_source(e, &local_source, field_lookup)
                    {
                        Self::record_read_constraint(
                            constraints,
                            fk,
                            JavaType::Object("java/lang/Throwable".to_string()),
                            guarded,
                        );
                    }
                }
                JirTerminator::TableSwitch { index: e, .. }
                | JirTerminator::LookupSwitch { key: e, .. } => {
                    Self::collect_expr_constraints(
                        e,
                        &local_source,
                        field_lookup,
                        skeleton,
                        constraints,
                    );
                }
                _ => {}
            }
        }
    }

    fn step_local_state(
        stmt: &JirStmt,
        local_source: &mut [Option<FieldSource>],
        local_type: &mut [LocalRefTy],
        field_lookup: &HashMap<(String, String), u32>,
        skeleton: &FieldSkeleton,
        str_rc: &Rc<JavaType>,
    ) {
        match stmt {
            JirStmt::Assign { dst, expr } => {
                let d = dst.0 as usize;
                if d >= local_type.len() {
                    return;
                }
                match expr {
                    JirExpr::Local(src, declared) => {
                        let s = src.0 as usize;
                        local_type[d] = match local_type.get(s) {
                            Some(LocalRefTy::Ref(r)) => {
                                if !matches!(r.as_ref(), JavaType::Object(o) if o == "java/lang/Object")
                                    && **r != JavaType::Unknown
                                {
                                    LocalRefTy::Ref(Rc::clone(r))
                                } else if declared.is_reference()
                                    && !matches!(declared, JavaType::Object(o) if o == "java/lang/Object")
                                {
                                    LocalRefTy::Ref(Rc::new(declared.clone()))
                                } else {
                                    LocalRefTy::Ref(Rc::clone(r))
                                }
                            }
                            Some(LocalRefTy::Null) => {
                                if declared.is_reference()
                                    && !matches!(declared, JavaType::Object(o) if o == "java/lang/Object")
                                {
                                    LocalRefTy::Ref(Rc::new(declared.clone()))
                                } else {
                                    LocalRefTy::Null
                                }
                            }
                            _ => {
                                if declared.is_reference() {
                                    if *declared == JavaType::Null {
                                        LocalRefTy::Null
                                    } else {
                                        LocalRefTy::Ref(Rc::new(declared.clone()))
                                    }
                                } else {
                                    LocalRefTy::NonRef
                                }
                            }
                        };
                        local_source[d] = local_source.get(s).copied().flatten();
                    }
                    JirExpr::ConstNull => {
                        local_type[d] = LocalRefTy::Null;
                        local_source[d] = None;
                    }
                    JirExpr::ConstString(_) => {
                        local_type[d] = LocalRefTy::Ref(Rc::clone(str_rc));
                        local_source[d] = None;
                    }
                    _ => {
                        let next_ty = Self::infer_expr_type(expr, local_type, skeleton);
                        local_type[d] = if next_ty == JavaType::Null {
                            LocalRefTy::Null
                        } else if next_ty.is_reference() {
                            LocalRefTy::Ref(Rc::new(next_ty))
                        } else {
                            LocalRefTy::NonRef
                        };
                        local_source[d] = match expr {
                            JirExpr::LoadField { owner, name, .. } => field_lookup
                                .get(&(owner.clone(), name.clone()))
                                .map(|&fk| (fk, false)),
                            JirExpr::CheckCast { expr: inner, .. } => {
                                Self::resolve_expr_field_source(inner, local_source, field_lookup)
                                    .map(|(fk, _)| (fk, true))
                            }
                            _ => None,
                        };
                    }
                }
            }
            JirStmt::Invoke {
                dst: Some(dst),
                desc,
                return_type,
                ..
            } => {
                let d = dst.0 as usize;
                if d >= local_type.len() {
                    return;
                }
                local_source[d] = None;
                let parsed_ret = Self::parse_descriptor_return(desc);
                let eff_ret = if parsed_ret != JavaType::Unknown {
                    parsed_ret
                } else {
                    return_type.clone()
                };
                local_type[d] = if eff_ret == JavaType::Null {
                    LocalRefTy::Null
                } else if eff_ret.is_reference() {
                    LocalRefTy::Ref(Rc::new(eff_ret))
                } else {
                    LocalRefTy::NonRef
                };
            }
            JirStmt::NewInstance {
                dst: Some(dst),
                class_name,
                ..
            } => {
                let d = dst.0 as usize;
                if d < local_type.len() {
                    local_source[d] = None;
                    local_type[d] = LocalRefTy::Ref(Rc::new(JavaType::Object(class_name.clone())));
                }
            }
            JirStmt::StringConcat { dst, .. } => {
                let d = dst.0 as usize;
                if d < local_type.len() {
                    local_source[d] = None;
                    local_type[d] = LocalRefTy::Ref(Rc::clone(str_rc));
                }
            }
            _ => {}
        }
    }

    fn infer_expr_type(
        expr: &JirExpr,
        local_type: &[LocalRefTy],
        skeleton: &FieldSkeleton,
    ) -> JavaType {
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        match expr {
            JirExpr::Local(id, declared) => match local_type.get(id.0 as usize) {
                Some(LocalRefTy::Ref(tracked)) => {
                    if **tracked != obj_ty && **tracked != JavaType::Unknown {
                        return (**tracked).clone();
                    }
                    if declared.is_reference() && *declared != obj_ty {
                        return declared.clone();
                    }
                    (**tracked).clone()
                }
                Some(LocalRefTy::Null) => {
                    if declared.is_reference() && *declared != obj_ty {
                        return declared.clone();
                    }
                    JavaType::Null
                }
                _ => declared.clone(),
            },
            JirExpr::ConstNull => JavaType::Null,
            JirExpr::ConstString(_) => JavaType::Object("java/lang/String".to_string()),
            JirExpr::ConstClass(_) => JavaType::Object("java/lang/Class".to_string()),
            JirExpr::NewObject(_) => expr.get_type(),
            JirExpr::NewArray { elem_type, .. } => JavaType::Array(Box::new(elem_type.clone())),
            JirExpr::LoadStatic {
                desc, java_type, ..
            }
            | JirExpr::LoadField {
                desc, java_type, ..
            } => {
                let actual = JavaType::from_descriptor(desc);
                if actual.is_reference() && actual != obj_ty {
                    actual
                } else {
                    java_type.clone()
                }
            }
            JirExpr::LoadArray {
                array, elem_type, ..
            } => {
                if let JavaType::Array(ae) = Self::infer_expr_type(array, local_type, skeleton)
                    && ae.is_reference()
                    && *ae != obj_ty
                {
                    return *ae;
                }
                elem_type.clone()
            }
            JirExpr::CheckCast {
                class_name,
                java_type,
                ..
            } => {
                if class_name != "java/lang/Object" {
                    if class_name.starts_with('[') {
                        JavaType::from_descriptor(class_name)
                    } else {
                        JavaType::Object(class_name.clone())
                    }
                } else {
                    java_type.clone()
                }
            }
            JirExpr::Select {
                true_val,
                false_val,
                ..
            } => {
                let t1 = Self::infer_expr_type(true_val, local_type, skeleton);
                let t2 = Self::infer_expr_type(false_val, local_type, skeleton);
                if t1.is_reference() && t2.is_reference() {
                    skeleton.lca_type(&t1, &t2)
                } else {
                    expr.get_type()
                }
            }
            JirExpr::StringUtf16Bytes(_) => JavaType::Array(Box::new(JavaType::Byte)),
            JirExpr::InvokeDynamicLambda { info, .. } => {
                JavaType::Object(info.get_interface_name().to_string())
            }
            _ => expr.get_type(),
        }
    }

    fn record_read_constraint(
        constraints: &mut HashMap<u32, FieldConstraints>,
        fk: u32,
        ty: JavaType,
        guarded: bool,
    ) {
        let entry = constraints.entry(fk).or_default();
        if guarded {
            entry.cast_read_types.push(ty);
        } else {
            entry.mandatory_read_types.push(ty);
        }
    }

    fn collect_expr_constraints(
        expr: &JirExpr,
        local_source: &[Option<FieldSource>],
        field_lookup: &HashMap<(String, String), u32>,
        skeleton: &FieldSkeleton,
        constraints: &mut HashMap<u32, FieldConstraints>,
    ) {
        match expr {
            JirExpr::LoadField { object, owner, .. } => {
                Self::collect_expr_constraints(
                    object,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                if !owner.starts_with('[')
                    && owner != "java/lang/Object"
                    && let Some((fk, guarded)) =
                        Self::resolve_expr_field_source(object, local_source, field_lookup)
                {
                    Self::record_read_constraint(
                        constraints,
                        fk,
                        JavaType::Object(owner.clone()),
                        guarded,
                    );
                }
            }
            JirExpr::LoadArray {
                array,
                index,
                elem_type,
            } => {
                Self::collect_expr_constraints(
                    array,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                Self::collect_expr_constraints(
                    index,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                if let Some((fk, guarded)) =
                    Self::resolve_expr_field_source(array, local_source, field_lookup)
                {
                    Self::record_read_constraint(
                        constraints,
                        fk,
                        JavaType::Array(Box::new(elem_type.clone())),
                        guarded,
                    );
                }
            }
            JirExpr::LoadUtf16CharLE {
                byte_array,
                byte_index,
            } => {
                Self::collect_expr_constraints(
                    byte_array,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                Self::collect_expr_constraints(
                    byte_index,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                if let Some((fk, guarded)) =
                    Self::resolve_expr_field_source(byte_array, local_source, field_lookup)
                {
                    Self::record_read_constraint(
                        constraints,
                        fk,
                        JavaType::Array(Box::new(JavaType::Byte)),
                        guarded,
                    );
                }
            }
            JirExpr::StringUtf16Bytes(inner) => {
                Self::collect_expr_constraints(
                    inner,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                if let Some((fk, guarded)) =
                    Self::resolve_expr_field_source(inner, local_source, field_lookup)
                {
                    Self::record_read_constraint(
                        constraints,
                        fk,
                        JavaType::Object("java/lang/String".to_string()),
                        guarded,
                    );
                }
            }
            JirExpr::CheckCast {
                expr: inner,
                class_name,
                ..
            } => {
                Self::collect_expr_constraints(
                    inner,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                if class_name != "java/lang/Object"
                    && let Some((fk, _)) =
                        Self::resolve_expr_field_source(inner, local_source, field_lookup)
                {
                    let cast_ty = if class_name.starts_with('[') {
                        JavaType::from_descriptor(class_name)
                    } else {
                        JavaType::Object(class_name.clone())
                    };
                    constraints
                        .entry(fk)
                        .or_default()
                        .cast_read_types
                        .push(skeleton.to_public_accessible_type(&cast_ty));
                }
            }
            JirExpr::ArrayLength(inner)
            | JirExpr::NewArray { length: inner, .. }
            | JirExpr::InstanceOf { expr: inner, .. }
            | JirExpr::Unary { operand: inner, .. } => {
                Self::collect_expr_constraints(
                    inner,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::collect_expr_constraints(
                    lhs,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                Self::collect_expr_constraints(
                    rhs,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::collect_expr_constraints(
                    lhs,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                Self::collect_expr_constraints(
                    rhs,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                Self::collect_expr_constraints(
                    true_val,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
                Self::collect_expr_constraints(
                    false_val,
                    local_source,
                    field_lookup,
                    skeleton,
                    constraints,
                );
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                for a in captured_args {
                    Self::collect_expr_constraints(
                        a,
                        local_source,
                        field_lookup,
                        skeleton,
                        constraints,
                    );
                }
            }
            _ => {}
        }
    }

    fn resolve_expr_field_source(
        expr: &JirExpr,
        local_source: &[Option<FieldSource>],
        field_lookup: &HashMap<(String, String), u32>,
    ) -> Option<FieldSource> {
        match expr {
            JirExpr::Local(id, _) => local_source.get(id.0 as usize).copied().flatten(),
            JirExpr::LoadField { owner, name, .. } => field_lookup
                .get(&(owner.clone(), name.clone()))
                .map(|&fk| (fk, false)),
            JirExpr::CheckCast { expr: inner, .. } => {
                Self::resolve_expr_field_source(inner, local_source, field_lookup)
                    .map(|(fk, _)| (fk, true))
            }
            _ => None,
        }
    }

    fn rewrite_method_fields(
        method: &mut JirMethod,
        field_lookup: &HashMap<(String, String), (String, usize)>,
        resolved_specs: &BTreeMap<(String, usize), FieldSpec>,
    ) -> usize {
        let mut count = 0usize;
        for blk in method.get_blocks_mut() {
            for stmt in blk.get_stmts_mut() {
                match stmt {
                    JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                        count += Self::rewrite_expr_fields(expr, field_lookup, resolved_specs);
                    }
                    JirStmt::StoreField {
                        object,
                        owner,
                        name,
                        desc,
                        value,
                    } => {
                        count += Self::rewrite_expr_fields(object, field_lookup, resolved_specs);
                        count += Self::rewrite_expr_fields(value, field_lookup, resolved_specs);
                        if let Some(fk) = field_lookup.get(&(owner.clone(), name.clone()))
                            && let Some(spec) = resolved_specs.get(fk)
                        {
                            let new_desc = spec.get_java_type().get_descriptor();
                            if *owner != fk.0 || *name != spec.get_name() || *desc != new_desc {
                                *owner = fk.0.clone();
                                *name = spec.get_name().to_string();
                                *desc = new_desc;
                                count += 1;
                            }
                        }
                    }
                    JirStmt::StoreArray {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        count += Self::rewrite_expr_fields(array, field_lookup, resolved_specs);
                        count += Self::rewrite_expr_fields(index, field_lookup, resolved_specs);
                        count += Self::rewrite_expr_fields(value, field_lookup, resolved_specs);
                    }
                    JirStmt::Invoke { args, .. }
                    | JirStmt::NewInstance { args, .. }
                    | JirStmt::StringConcat { args, .. } => {
                        for a in args {
                            count += Self::rewrite_expr_fields(a, field_lookup, resolved_specs);
                        }
                    }
                    JirStmt::DiagnosticStub { .. } => {}
                }
            }
            let mut term = blk.get_terminator().clone();
            match &mut term {
                JirTerminator::CondBranch { lhs, rhs, .. } => {
                    count += Self::rewrite_expr_fields(lhs, field_lookup, resolved_specs);
                    count += Self::rewrite_expr_fields(rhs, field_lookup, resolved_specs);
                }
                JirTerminator::Return(Some(e))
                | JirTerminator::Rethrow(e)
                | JirTerminator::TableSwitch { index: e, .. }
                | JirTerminator::LookupSwitch { key: e, .. } => {
                    count += Self::rewrite_expr_fields(e, field_lookup, resolved_specs);
                }
                _ => {}
            }
            blk.set_terminator(term);
        }
        count
    }

    fn rewrite_expr_fields(
        expr: &mut JirExpr,
        field_lookup: &HashMap<(String, String), (String, usize)>,
        resolved_specs: &BTreeMap<(String, usize), FieldSpec>,
    ) -> usize {
        let mut count = 0usize;
        match expr {
            JirExpr::LoadField {
                object,
                owner,
                name,
                desc,
                java_type,
            } => {
                count += Self::rewrite_expr_fields(object, field_lookup, resolved_specs);
                if let Some(fk) = field_lookup.get(&(owner.clone(), name.clone()))
                    && let Some(spec) = resolved_specs.get(fk)
                {
                    let new_desc = spec.get_java_type().get_descriptor();
                    let new_expr_ty = if spec.get_java_type().is_int_like() {
                        JavaType::Int
                    } else {
                        spec.get_java_type().clone()
                    };
                    if *owner != fk.0
                        || *name != spec.get_name()
                        || *desc != new_desc
                        || *java_type != new_expr_ty
                    {
                        *owner = fk.0.clone();
                        *name = spec.get_name().to_string();
                        *desc = new_desc;
                        *java_type = new_expr_ty;
                        count += 1;
                    }
                }
            }
            JirExpr::ArrayLength(inner)
            | JirExpr::StringUtf16Bytes(inner)
            | JirExpr::NewArray { length: inner, .. }
            | JirExpr::InstanceOf { expr: inner, .. }
            | JirExpr::CheckCast { expr: inner, .. }
            | JirExpr::Unary { operand: inner, .. } => {
                count += Self::rewrite_expr_fields(inner, field_lookup, resolved_specs);
            }
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                count += Self::rewrite_expr_fields(array, field_lookup, resolved_specs);
                count += Self::rewrite_expr_fields(index, field_lookup, resolved_specs);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                count += Self::rewrite_expr_fields(lhs, field_lookup, resolved_specs);
                count += Self::rewrite_expr_fields(rhs, field_lookup, resolved_specs);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                count += Self::rewrite_expr_fields(lhs, field_lookup, resolved_specs);
                count += Self::rewrite_expr_fields(rhs, field_lookup, resolved_specs);
                count += Self::rewrite_expr_fields(true_val, field_lookup, resolved_specs);
                count += Self::rewrite_expr_fields(false_val, field_lookup, resolved_specs);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                for a in captured_args {
                    count += Self::rewrite_expr_fields(a, field_lookup, resolved_specs);
                }
            }
            _ => {}
        }
        count
    }

    fn parse_descriptor_params(desc: &str) -> Vec<JavaType> {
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
        params
    }

    fn parse_descriptor_return(desc: &str) -> JavaType {
        if let Some(idx) = desc.rfind(')') {
            JavaType::from_descriptor(&desc[idx + 1..])
        } else {
            JavaType::Unknown
        }
    }
}
