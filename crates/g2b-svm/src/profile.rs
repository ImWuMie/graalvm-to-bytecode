use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct DynamicHubOffsets {
    pub vtable_length: usize,
    pub type_id: usize,
    pub monitor_offset: usize,
    pub name: usize,
    pub component_type: usize,
    pub companion: usize,
    pub layout_encoding: usize,
    pub reference_map_index: usize,
    pub flags: usize,
    pub vtable_base: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompanionOffsets {
    pub module: usize,
    pub super_hub: usize,
    pub source_file_name: usize,
    pub nest_host: usize,
    pub simple_binary_name: usize,
    pub declaring_class: usize,
    pub signature: usize,
    pub array_hub: usize,
    pub interfaces_encoding: usize,
    pub enum_constants_ref: usize,
    pub class_init_info: usize,
    pub reflection_metadata: usize,
    pub hub_metadata: usize,
    pub class_loader: usize,
    pub modifiers: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImageCodeInfoOffsets {
    pub object_fields: usize,
    pub code_start: usize,
    pub code_size: usize,
    pub data_offset: usize,
    pub data_size: usize,
    pub code_and_data_size: usize,
    pub code_info_index: usize,
    pub code_info_encodings: usize,
    pub reference_map_encoding: usize,
    pub frame_info_encodings: usize,
    pub object_constants: usize,
    pub classes: usize,
    pub member_names: usize,
    pub other_strings: usize,
    pub method_table: usize,
    pub method_table_first_id: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct StringOffsets {
    pub value: usize,
    pub hash: usize,
    pub coder: usize,
    pub hash_is_zero: usize,
}

pub trait SvmLayoutProfile: Send + Sync {
    fn get_profile_name(&self) -> &str;
    fn get_jdk_major_version(&self) -> u16;
    fn get_classfile_major_version(&self) -> u16;
    fn get_heap_section_candidates(&self) -> &[&str];
    fn get_alignment_shift(&self) -> u32;
    fn get_hub_reserved_bits(&self) -> u32;
    fn get_code_info_index_granularity(&self) -> u64;
    fn get_array_length_offset(&self) -> usize;
    fn get_array_base_offset(&self) -> usize;
    fn get_string_offsets(&self) -> StringOffsets;
    fn get_hub_offsets(&self) -> DynamicHubOffsets;
    fn get_companion_offsets(&self) -> CompanionOffsets;
    fn get_image_code_info_offsets(&self) -> ImageCodeInfoOffsets;
}

pub struct GraalVm25X64SerialProfile;

impl GraalVm25X64SerialProfile {
    pub fn new() -> Self {
        Self
    }
}

impl Default for GraalVm25X64SerialProfile {
    fn default() -> Self {
        Self::new()
    }
}

impl SvmLayoutProfile for GraalVm25X64SerialProfile {
    fn get_profile_name(&self) -> &str {
        "Oracle GraalVM 25 (x86_64, Serial GC, Compressed References)"
    }

    fn get_jdk_major_version(&self) -> u16 {
        25
    }

    fn get_classfile_major_version(&self) -> u16 {
        69
    }

    fn get_heap_section_candidates(&self) -> &[&str] {
        &[".svm_hea", ".svm_heap"]
    }

    fn get_alignment_shift(&self) -> u32 {
        3
    }

    fn get_hub_reserved_bits(&self) -> u32 {
        5
    }

    fn get_code_info_index_granularity(&self) -> u64 {
        256
    }

    fn get_array_length_offset(&self) -> usize {
        4
    }

    fn get_array_base_offset(&self) -> usize {
        8
    }

    fn get_string_offsets(&self) -> StringOffsets {
        StringOffsets {
            value: 0x04,
            hash: 0x08,
            coder: 0x0c,
            hash_is_zero: 0x0d,
        }
    }

    fn get_hub_offsets(&self) -> DynamicHubOffsets {
        DynamicHubOffsets {
            vtable_length: 0x04,
            type_id: 0x08,
            monitor_offset: 0x1e,
            name: 0x20,
            component_type: 0x24,
            companion: 0x28,
            layout_encoding: 0x2c,
            reference_map_index: 0x30,
            flags: 0x38,
            vtable_base: 0x40,
        }
    }

    fn get_companion_offsets(&self) -> CompanionOffsets {
        CompanionOffsets {
            module: 0x04,
            super_hub: 0x08,
            source_file_name: 0x0c,
            nest_host: 0x10,
            simple_binary_name: 0x14,
            declaring_class: 0x18,
            signature: 0x1c,
            array_hub: 0x20,
            interfaces_encoding: 0x24,
            enum_constants_ref: 0x28,
            class_init_info: 0x2c,
            reflection_metadata: 0x30,
            hub_metadata: 0x34,
            class_loader: 0x38,
            modifiers: 0x50,
        }
    }

    fn get_image_code_info_offsets(&self) -> ImageCodeInfoOffsets {
        ImageCodeInfoOffsets {
            object_fields: 0x04,
            code_start: 0x08,
            code_size: 0x10,
            data_offset: 0x18,
            data_size: 0x20,
            code_and_data_size: 0x28,
            code_info_index: 0x30,
            code_info_encodings: 0x34,
            reference_map_encoding: 0x38,
            frame_info_encodings: 0x3c,
            object_constants: 0x40,
            classes: 0x44,
            member_names: 0x48,
            other_strings: 0x4c,
            method_table: 0x50,
            method_table_first_id: 0x54,
        }
    }
}
