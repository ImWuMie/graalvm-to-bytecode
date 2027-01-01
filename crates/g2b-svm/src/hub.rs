use serde::{Deserialize, Serialize};

use crate::field_meta::{EnumConstantInfo, ReflectedFieldInfo};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HubKind {
    Neutral,
    Primitive,
    Interface,
    Abstract,
    PureInstance { instance_size: u32 },
    PrimitiveArray { base_offset: u32, index_shift: u32 },
    ObjectArray { base_offset: u32, index_shift: u32 },
    HybridPrimitive { base_offset: u32, index_shift: u32 },
    HybridObject { base_offset: u32, index_shift: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LayoutEncoding {
    raw: i32,
}

impl LayoutEncoding {
    pub fn new(raw: i32) -> Self {
        Self { raw }
    }

    pub fn decode_kind(&self) -> HubKind {
        if self.raw == 0 {
            return HubKind::Neutral;
        }
        if self.raw == 1 {
            return HubKind::Primitive;
        }
        if self.raw == 2 {
            return HubKind::Interface;
        }
        if self.raw == 3 {
            return HubKind::Abstract;
        }
        if self.raw > 3 {
            return HubKind::PureInstance {
                instance_size: self.raw as u32,
            };
        }
        let u = self.raw as u32;
        let tag = (u >> 29) & 0x7;
        let base_offset = (u >> 8) & 0x0fff;
        let index_shift = u & 0xff;
        match tag {
            7 => HubKind::PrimitiveArray {
                base_offset,
                index_shift,
            },
            6 => HubKind::HybridPrimitive {
                base_offset,
                index_shift,
            },
            5 => HubKind::ObjectArray {
                base_offset,
                index_shift,
            },
            _ => HubKind::HybridObject {
                base_offset,
                index_shift,
            },
        }
    }

    pub fn get_raw(&self) -> i32 {
        self.raw
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DynamicHubInfo {
    heap_offset: usize,
    name: String,
    super_name: Option<String>,
    super_hub_offset: Option<usize>,
    component_hub_offset: Option<usize>,
    source_file_name: Option<String>,
    class_loader_name: Option<String>,
    modifiers: u32,
    flags: u16,
    layout_encoding: LayoutEncoding,
    reference_map_index: i32,
    monitor_offset: u16,
    reference_offsets: Vec<usize>,
    has_reference_map: bool,
    reflected_fields: Vec<ReflectedFieldInfo>,
    enum_constants: Vec<EnumConstantInfo>,
    interfaces: Vec<String>,
    vtable: Vec<u64>,
    companion_offset: Option<usize>,
    enum_constants_offset: Option<usize>,
}

impl DynamicHubInfo {
    pub(crate) fn rename_classes(&mut self, rename: &impl Fn(&mut String)) {
        rename(&mut self.name);
        if let Some(name) = &mut self.super_name {
            rename(name);
        }
        for name in &mut self.interfaces {
            rename(name);
        }
        for field in &mut self.reflected_fields {
            field.rename_type(rename);
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new(
        heap_offset: usize,
        name: String,
        super_name: Option<String>,
        super_hub_offset: Option<usize>,
        component_hub_offset: Option<usize>,
        source_file_name: Option<String>,
        class_loader_name: Option<String>,
        modifiers: u32,
        flags: u16,
        layout_encoding: LayoutEncoding,
        reference_map_index: i32,
        interfaces: Vec<String>,
        vtable: Vec<u64>,
        companion_offset: Option<usize>,
        enum_constants_offset: Option<usize>,
    ) -> Self {
        Self {
            heap_offset,
            name,
            super_name,
            super_hub_offset,
            component_hub_offset,
            source_file_name,
            class_loader_name,
            modifiers,
            flags,
            layout_encoding,
            reference_map_index,
            monitor_offset: 0,
            reference_offsets: Vec::new(),
            has_reference_map: false,
            reflected_fields: Vec::new(),
            enum_constants: Vec::new(),
            interfaces,
            vtable,
            companion_offset,
            enum_constants_offset,
        }
    }

    pub fn is_reference_offset(&self, offset: usize) -> bool {
        self.reference_offsets.binary_search(&offset).is_ok()
    }

    pub fn has_decoded_reference_map(&self) -> bool {
        self.has_reference_map
    }

    pub fn is_array(&self) -> bool {
        self.name.starts_with('[')
    }

    pub fn is_primitive(&self) -> bool {
        matches!(self.layout_encoding.decode_kind(), HubKind::Primitive)
    }

    pub fn is_interface(&self) -> bool {
        matches!(self.layout_encoding.decode_kind(), HubKind::Interface)
            || (self.modifiers & 0x0200) != 0
    }

    pub fn is_lambda_class(&self) -> bool {
        self.name.contains("$$Lambda/") || self.name.contains("$$Lambda$")
    }

    pub fn is_proxy_class(&self) -> bool {
        self.name.contains("$Proxy")
    }

    pub fn is_app_class_loader(&self) -> bool {
        self.class_loader_name
            .as_deref()
            .is_some_and(|n| n.contains("AppClassLoader"))
    }

    pub fn get_internal_name(&self) -> String {
        self.name.replace('.', "/")
    }

    pub fn get_heap_offset(&self) -> usize {
        self.heap_offset
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_super_name(&self) -> Option<&str> {
        self.super_name.as_deref()
    }

    pub fn get_super_hub_offset(&self) -> Option<usize> {
        self.super_hub_offset
    }

    pub fn get_component_hub_offset(&self) -> Option<usize> {
        self.component_hub_offset
    }

    pub fn get_source_file_name(&self) -> Option<&str> {
        self.source_file_name.as_deref()
    }

    pub fn get_class_loader_name(&self) -> Option<&str> {
        self.class_loader_name.as_deref()
    }

    pub fn get_modifiers(&self) -> u32 {
        self.modifiers
    }

    pub fn get_flags(&self) -> u16 {
        self.flags
    }

    pub fn get_layout_encoding(&self) -> LayoutEncoding {
        self.layout_encoding
    }

    pub fn get_reference_map_index(&self) -> i32 {
        self.reference_map_index
    }

    pub fn set_reference_map_index(&mut self, index: i32) {
        self.reference_map_index = index;
    }

    pub fn get_monitor_offset(&self) -> u16 {
        self.monitor_offset
    }

    pub fn set_monitor_offset(&mut self, offset: u16) {
        self.monitor_offset = offset;
    }

    pub fn get_reference_offsets(&self) -> &[usize] {
        &self.reference_offsets
    }

    pub fn set_reference_offsets(&mut self, offsets: Vec<usize>, decoded: bool) {
        self.reference_offsets = offsets;
        self.has_reference_map = decoded;
    }

    pub fn get_reflected_fields(&self) -> &[ReflectedFieldInfo] {
        &self.reflected_fields
    }

    pub fn set_reflected_fields(&mut self, fields: Vec<ReflectedFieldInfo>) {
        self.reflected_fields = fields;
    }

    pub fn get_enum_constants(&self) -> &[EnumConstantInfo] {
        &self.enum_constants
    }

    pub fn set_enum_constants(&mut self, constants: Vec<EnumConstantInfo>) {
        self.enum_constants = constants;
    }

    pub fn get_interfaces(&self) -> &[String] {
        &self.interfaces
    }

    pub fn get_vtable(&self) -> &[u64] {
        &self.vtable
    }

    pub fn get_companion_offset(&self) -> Option<usize> {
        self.companion_offset
    }

    pub fn get_enum_constants_offset(&self) -> Option<usize> {
        self.enum_constants_offset
    }
}
