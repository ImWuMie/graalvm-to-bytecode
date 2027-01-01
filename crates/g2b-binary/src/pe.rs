use std::fs;
use std::path::Path;

use object::pe::{
    IMAGE_DIRECTORY_ENTRY_BASERELOC, IMAGE_DIRECTORY_ENTRY_EXCEPTION, IMAGE_SCN_MEM_EXECUTE,
    IMAGE_SCN_MEM_WRITE,
};
use object::read::pe::PeFile64;
use object::{LittleEndian as LE, Object, ObjectSection};

use crate::{
    Architecture, BinaryError, BinaryFormat, BinaryImage, BinaryResult, FunctionBounds,
    RelocationEntry, SectionInfo,
};

pub struct PeImage {
    data: Vec<u8>,
    image_base: u64,
    entry_point: u64,
    sections: Vec<SectionInfo>,
    functions: Vec<FunctionBounds>,
    relocations: Vec<RelocationEntry>,
}

impl PeImage {
    pub fn from_file(path: impl AsRef<Path>) -> BinaryResult<Self> {
        let data = fs::read(path)?;
        Self::from_bytes(data)
    }

    pub fn from_bytes(data: Vec<u8>) -> BinaryResult<Self> {
        let pe = PeFile64::parse(data.as_slice())
            .map_err(|e| BinaryError::Parse(format!("invalid PE64 file: {e}")))?;

        let image_base = pe.relative_address_base();
        let entry_point = pe.entry();

        let mut sections = Vec::new();
        for section in pe.sections() {
            let name = section
                .name()
                .map_err(|e| BinaryError::Parse(format!("invalid section name: {e}")))?
                .to_string();
            let virtual_address = section.address();
            let virtual_size = section.size();
            let (raw_offset, raw_size) = section.file_range().unwrap_or((0, 0));
            let characteristics = match section.flags() {
                object::SectionFlags::Coff { characteristics } => characteristics,
                _ => 0,
            };
            let executable = (characteristics & IMAGE_SCN_MEM_EXECUTE) != 0;
            let writable = (characteristics & IMAGE_SCN_MEM_WRITE) != 0;
            sections.push(SectionInfo::new(
                name,
                virtual_address,
                virtual_size,
                raw_offset,
                raw_size,
                executable,
                writable,
            ));
        }

        let functions = Self::parse_pdata(&pe, &data, image_base, &sections);
        let relocations = Self::parse_relocs(&pe, &data, image_base, &sections);

        Ok(Self {
            data,
            image_base,
            entry_point,
            sections,
            functions,
            relocations,
        })
    }

    fn parse_pdata(
        pe: &PeFile64<'_>,
        data: &[u8],
        image_base: u64,
        sections: &[SectionInfo],
    ) -> Vec<FunctionBounds> {
        let mut bounds = Vec::new();
        let Some(dir) = pe.data_directory(IMAGE_DIRECTORY_ENTRY_EXCEPTION) else {
            return bounds;
        };
        let rva = dir.virtual_address.get(LE) as u64;
        let size = dir.size.get(LE) as usize;
        if rva == 0 || size < 12 {
            return bounds;
        }
        let Some(raw_off) = Self::resolve_va_to_offset(image_base + rva, sections) else {
            return bounds;
        };
        let end = raw_off.saturating_add(size).min(data.len());
        let slice = &data[raw_off..end];
        for chunk in slice.chunks_exact(12) {
            let begin_rva = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]) as u64;
            let end_rva = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]) as u64;
            if begin_rva != 0 && end_rva > begin_rva {
                bounds.push(FunctionBounds::new(
                    image_base + begin_rva,
                    image_base + end_rva,
                ));
            }
        }
        bounds.sort_by_key(|b| b.get_start_va());
        bounds
    }

    fn parse_relocs(
        pe: &PeFile64<'_>,
        data: &[u8],
        image_base: u64,
        sections: &[SectionInfo],
    ) -> Vec<RelocationEntry> {
        let mut entries = Vec::new();
        let Some(dir) = pe.data_directory(IMAGE_DIRECTORY_ENTRY_BASERELOC) else {
            return entries;
        };
        let rva = dir.virtual_address.get(LE) as u64;
        let size = dir.size.get(LE) as usize;
        if rva == 0 || size < 8 {
            return entries;
        }
        let Some(raw_off) = Self::resolve_va_to_offset(image_base + rva, sections) else {
            return entries;
        };
        let end = raw_off.saturating_add(size).min(data.len());
        let mut cursor = raw_off;
        while cursor + 8 <= end {
            let page_rva = u32::from_le_bytes([
                data[cursor],
                data[cursor + 1],
                data[cursor + 2],
                data[cursor + 3],
            ]) as u64;
            let block_size = u32::from_le_bytes([
                data[cursor + 4],
                data[cursor + 5],
                data[cursor + 6],
                data[cursor + 7],
            ]) as usize;
            if block_size < 8 || cursor + block_size > end {
                break;
            }
            let count = (block_size - 8) / 2;
            for i in 0..count {
                let off = cursor + 8 + i * 2;
                let word = u16::from_le_bytes([data[off], data[off + 1]]);
                let kind = word >> 12;
                let delta = (word & 0x0fff) as u64;
                if kind != 0 {
                    entries.push(RelocationEntry::new(image_base + page_rva + delta, kind));
                }
            }
            cursor += block_size;
        }
        entries
    }

    fn resolve_va_to_offset(va: u64, sections: &[SectionInfo]) -> Option<usize> {
        for sec in sections {
            if va >= sec.get_virtual_address()
                && va < sec.get_virtual_address() + sec.get_raw_size()
            {
                let delta = va - sec.get_virtual_address();
                return Some((sec.get_raw_offset() + delta) as usize);
            }
        }
        None
    }
}

impl BinaryImage for PeImage {
    fn get_format(&self) -> BinaryFormat {
        BinaryFormat::Pe
    }

    fn get_architecture(&self) -> Architecture {
        Architecture::X86_64
    }

    fn get_image_base(&self) -> u64 {
        self.image_base
    }

    fn get_entry_point(&self) -> u64 {
        self.entry_point
    }

    fn get_sections(&self) -> &[SectionInfo] {
        &self.sections
    }

    fn get_section_by_name(&self, name: &str) -> Option<&SectionInfo> {
        self.sections.iter().find(|s| s.get_name() == name)
    }

    fn get_section_bytes(&self, name: &str) -> BinaryResult<&[u8]> {
        let sec = self
            .get_section_by_name(name)
            .ok_or_else(|| BinaryError::SectionNotFound(name.to_string()))?;
        let start = sec.get_raw_offset() as usize;
        let len = sec.get_raw_size() as usize;
        let end = start.saturating_add(len).min(self.data.len());
        Ok(&self.data[start..end])
    }

    fn read_bytes_at_va(&self, va: u64, len: usize) -> BinaryResult<&[u8]> {
        let offset = self
            .va_to_file_offset(va)
            .ok_or(BinaryError::InvalidAddress(va))?;
        let end = offset.saturating_add(len);
        if end > self.data.len() {
            return Err(BinaryError::InvalidAddress(va));
        }
        Ok(&self.data[offset..end])
    }

    fn va_to_file_offset(&self, va: u64) -> Option<usize> {
        Self::resolve_va_to_offset(va, &self.sections)
    }

    fn get_function_bounds(&self) -> &[FunctionBounds] {
        &self.functions
    }

    fn find_function_bounds(&self, va: u64) -> Option<FunctionBounds> {
        let idx = self
            .functions
            .binary_search_by(|b| {
                if va < b.get_start_va() {
                    std::cmp::Ordering::Greater
                } else if va >= b.get_end_va() {
                    std::cmp::Ordering::Less
                } else {
                    std::cmp::Ordering::Equal
                }
            })
            .ok()?;
        Some(self.functions[idx])
    }

    fn get_relocations(&self) -> &[RelocationEntry] {
        &self.relocations
    }

    fn get_raw_data(&self) -> &[u8] {
        &self.data
    }
}
