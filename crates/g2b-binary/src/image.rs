use serde::{Deserialize, Serialize};

use crate::BinaryResult;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinaryFormat {
    Pe,
    Elf,
    MachO,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Architecture {
    X86_64,
    AArch64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SectionInfo {
    name: String,
    virtual_address: u64,
    virtual_size: u64,
    raw_offset: u64,
    raw_size: u64,
    executable: bool,
    writable: bool,
}

impl SectionInfo {
    pub fn new(
        name: String,
        virtual_address: u64,
        virtual_size: u64,
        raw_offset: u64,
        raw_size: u64,
        executable: bool,
        writable: bool,
    ) -> Self {
        Self {
            name,
            virtual_address,
            virtual_size,
            raw_offset,
            raw_size,
            executable,
            writable,
        }
    }

    pub fn contains_va(&self, va: u64) -> bool {
        va >= self.virtual_address && va < self.virtual_address + self.virtual_size
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_virtual_address(&self) -> u64 {
        self.virtual_address
    }

    pub fn get_virtual_size(&self) -> u64 {
        self.virtual_size
    }

    pub fn get_raw_offset(&self) -> u64 {
        self.raw_offset
    }

    pub fn get_raw_size(&self) -> u64 {
        self.raw_size
    }

    pub fn is_executable(&self) -> bool {
        self.executable
    }

    pub fn is_writable(&self) -> bool {
        self.writable
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionBounds {
    start_va: u64,
    end_va: u64,
}

impl FunctionBounds {
    pub fn new(start_va: u64, end_va: u64) -> Self {
        Self { start_va, end_va }
    }

    pub fn contains(&self, va: u64) -> bool {
        va >= self.start_va && va < self.end_va
    }

    pub fn get_start_va(&self) -> u64 {
        self.start_va
    }

    pub fn get_end_va(&self) -> u64 {
        self.end_va
    }

    pub fn get_size(&self) -> u64 {
        self.end_va.saturating_sub(self.start_va)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelocationEntry {
    virtual_address: u64,
    kind: u16,
}

impl RelocationEntry {
    pub fn new(virtual_address: u64, kind: u16) -> Self {
        Self {
            virtual_address,
            kind,
        }
    }

    pub fn get_virtual_address(&self) -> u64 {
        self.virtual_address
    }

    pub fn get_kind(&self) -> u16 {
        self.kind
    }
}

pub trait BinaryImage: Send + Sync {
    fn get_format(&self) -> BinaryFormat;
    fn get_architecture(&self) -> Architecture;
    fn get_image_base(&self) -> u64;
    fn get_entry_point(&self) -> u64;
    fn get_sections(&self) -> &[SectionInfo];
    fn get_section_by_name(&self, name: &str) -> Option<&SectionInfo>;
    fn get_section_bytes(&self, name: &str) -> BinaryResult<&[u8]>;
    fn read_bytes_at_va(&self, va: u64, len: usize) -> BinaryResult<&[u8]>;
    fn va_to_file_offset(&self, va: u64) -> Option<usize>;
    fn get_function_bounds(&self) -> &[FunctionBounds];
    fn find_function_bounds(&self, va: u64) -> Option<FunctionBounds>;
    fn get_relocations(&self) -> &[RelocationEntry];
    fn get_raw_data(&self) -> &[u8];
}
