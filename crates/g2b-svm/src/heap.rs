use serde::{Deserialize, Serialize};

use crate::{SvmError, SvmLayoutProfile, SvmResult};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HeapValue {
    Null,
    Bool(bool),
    Byte(i8),
    Short(i16),
    Char(u16),
    Int(i32),
    Long(i64),
    Float(f32),
    Double(f64),
    String(String),
    ByteArray(Vec<u8>),
    IntArray(Vec<i32>),
    LongArray(Vec<i64>),
    ObjectRef {
        heap_offset: usize,
        class_name: String,
    },
}

pub struct ImageHeap {
    bytes: Vec<u8>,
    section_va: u64,
    start_offset: usize,
    alignment_shift: u32,
    hub_reserved_bits: u32,
    array_length_offset: usize,
    array_base_offset: usize,
    string_value_offset: usize,
    string_coder_offset: usize,
    byte_array_hub: usize,
    string_hub: usize,
    class_hub: usize,
}

impl ImageHeap {
    pub fn new(
        bytes: Vec<u8>,
        section_va: u64,
        start_offset: usize,
        profile: &dyn SvmLayoutProfile,
        byte_array_hub: usize,
        string_hub: usize,
        class_hub: usize,
    ) -> Self {
        let str_off = profile.get_string_offsets();
        Self {
            bytes,
            section_va,
            start_offset,
            alignment_shift: profile.get_alignment_shift(),
            hub_reserved_bits: profile.get_hub_reserved_bits(),
            array_length_offset: profile.get_array_length_offset(),
            array_base_offset: profile.get_array_base_offset(),
            string_value_offset: str_off.value,
            string_coder_offset: str_off.coder,
            byte_array_hub,
            string_hub,
            class_hub,
        }
    }

    pub fn decode_compressed_ref(&self, compressed: u32) -> Option<usize> {
        if compressed == 0 {
            return None;
        }
        let shifted = (compressed as usize).checked_shl(self.alignment_shift)?;
        let off = shifted.checked_sub(self.start_offset)?;
        if off < self.bytes.len() {
            Some(off)
        } else {
            None
        }
    }

    pub fn encode_compressed_ref(&self, heap_offset: usize) -> u32 {
        ((heap_offset + self.start_offset) >> self.alignment_shift) as u32
    }

    pub fn decode_hub_from_header(&self, header: u32) -> Option<usize> {
        if header == 0 {
            return None;
        }
        let shifted = ((header >> self.hub_reserved_bits) as usize) << self.alignment_shift;
        let off = shifted.checked_sub(self.start_offset)?;
        if off < self.bytes.len() {
            Some(off)
        } else {
            None
        }
    }

    pub fn encode_hub_header_base(&self, hub_offset: usize) -> u32 {
        let compressed = self.encode_compressed_ref(hub_offset);
        compressed << self.hub_reserved_bits
    }

    pub fn hub_header_mask(&self) -> u32 {
        !((1u32 << self.hub_reserved_bits) - 1)
    }

    pub fn heap_base_va(&self) -> u64 {
        self.section_va.saturating_sub(self.start_offset as u64)
    }

    pub fn va_to_heap_offset(&self, va: u64) -> Option<usize> {
        let off = va.checked_sub(self.section_va)? as usize;
        if off < self.bytes.len() {
            Some(off)
        } else {
            None
        }
    }

    pub fn heap_offset_to_va(&self, heap_offset: usize) -> u64 {
        self.section_va + heap_offset as u64
    }

    pub fn read_u8(&self, offset: usize) -> SvmResult<u8> {
        self.bytes
            .get(offset)
            .copied()
            .ok_or(SvmError::InvalidHeapOffset(offset))
    }

    pub fn read_u16(&self, offset: usize) -> SvmResult<u16> {
        let slice = self.read_slice(offset, 2)?;
        Ok(u16::from_le_bytes([slice[0], slice[1]]))
    }

    pub fn read_u32(&self, offset: usize) -> SvmResult<u32> {
        let slice = self.read_slice(offset, 4)?;
        Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    }

    pub fn read_i32(&self, offset: usize) -> SvmResult<i32> {
        Ok(self.read_u32(offset)? as i32)
    }

    pub fn read_u64(&self, offset: usize) -> SvmResult<u64> {
        let slice = self.read_slice(offset, 8)?;
        Ok(u64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    }

    pub fn read_i64(&self, offset: usize) -> SvmResult<i64> {
        Ok(self.read_u64(offset)? as i64)
    }

    pub fn read_slice(&self, offset: usize, len: usize) -> SvmResult<&[u8]> {
        let end = offset
            .checked_add(len)
            .ok_or(SvmError::InvalidHeapOffset(offset))?;
        if end > self.bytes.len() {
            return Err(SvmError::InvalidHeapOffset(offset));
        }
        Ok(&self.bytes[offset..end])
    }

    pub fn read_ref_field(
        &self,
        obj_offset: usize,
        field_offset: usize,
    ) -> SvmResult<Option<usize>> {
        let raw = self.read_u32(obj_offset + field_offset)?;
        Ok(self.decode_compressed_ref(raw))
    }

    pub fn read_object_hub(&self, obj_offset: usize) -> SvmResult<Option<usize>> {
        let hdr = self.read_u32(obj_offset)?;
        Ok(self.decode_hub_from_header(hdr))
    }

    pub fn read_byte_array(&self, arr_offset: usize) -> SvmResult<&[u8]> {
        let len = self.read_u32(arr_offset + self.array_length_offset)? as usize;
        self.read_slice(arr_offset + self.array_base_offset, len)
    }

    pub fn read_int_array(&self, arr_offset: usize) -> SvmResult<Vec<i32>> {
        let len = self.read_u32(arr_offset + self.array_length_offset)? as usize;
        let bytes = self.read_slice(arr_offset + self.array_base_offset, len * 4)?;
        let mut out = Vec::with_capacity(len);
        for chunk in bytes.chunks_exact(4) {
            out.push(i32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        Ok(out)
    }

    fn object_array_data(&self, array: usize) -> SvmResult<&[u8]> {
        let invalid = || SvmError::InvalidHeapOffset(array);
        let length_at = array
            .checked_add(self.array_length_offset)
            .ok_or_else(invalid)?;
        let base = array
            .checked_add(self.array_base_offset)
            .ok_or_else(invalid)?;
        let len = self.read_u32(length_at)? as usize;
        self.read_slice(base, len.checked_mul(4).ok_or_else(invalid)?)
    }

    /// Look up a compressed reference by its byte displacement from the array header.
    /// A displacement outside the elements must not read an adjacent heap object.
    pub fn object_array_ref_at(&self, arr_offset: usize, displacement: usize) -> Option<usize> {
        let relative = displacement.checked_sub(self.array_base_offset)?;
        if !relative.is_multiple_of(4) {
            return None;
        }
        let elements = self.object_array_data(arr_offset).ok()?;
        let raw = u32::from_le_bytes(*elements.get(relative..)?.first_chunk()?);
        self.decode_compressed_ref(raw)
    }

    pub fn read_object_array(&self, arr_offset: usize) -> SvmResult<Vec<Option<usize>>> {
        let bytes = self.object_array_data(arr_offset)?;
        let mut out = Vec::with_capacity(bytes.len() / 4);
        for chunk in bytes.chunks_exact(4) {
            let raw = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            out.push(self.decode_compressed_ref(raw));
        }
        Ok(out)
    }

    pub fn read_java_string(&self, str_offset: usize) -> Option<String> {
        let hub = self.read_object_hub(str_offset).ok()??;
        if hub != self.string_hub {
            return None;
        }
        let val_off = self
            .read_ref_field(str_offset, self.string_value_offset)
            .ok()??;
        let val_hub = self.read_object_hub(val_off).ok()??;
        if val_hub != self.byte_array_hub {
            return None;
        }
        let len = self.read_u32(val_off + self.array_length_offset).ok()? as usize;
        if len > 1_048_576 {
            return None;
        }
        let raw = self
            .read_slice(val_off + self.array_base_offset, len)
            .ok()?;
        let coder = self.read_u8(str_offset + self.string_coder_offset).ok()?;
        if coder == 0 {
            Some(raw.iter().map(|&b| b as char).collect())
        } else {
            let units: Vec<u16> = raw
                .chunks_exact(2)
                .map(|c| u16::from_le_bytes([c[0], c[1]]))
                .collect();
            Some(String::from_utf16_lossy(&units))
        }
    }

    pub fn find_instances_of_hub(&self, hub_offset: usize) -> Vec<usize> {
        let mask = self.hub_header_mask();
        let target = self.encode_hub_header_base(hub_offset);
        let mut result = Vec::new();
        for (index, word) in self.bytes.chunks_exact(8).enumerate() {
            let hdr = u32::from_le_bytes([word[0], word[1], word[2], word[3]]);
            if (hdr & mask) == target {
                result.push(index * 8);
            }
        }
        result
    }

    pub fn get_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn get_section_va(&self) -> u64 {
        self.section_va
    }

    pub fn get_start_offset(&self) -> usize {
        self.start_offset
    }

    pub fn get_byte_array_hub(&self) -> usize {
        self.byte_array_hub
    }

    pub fn get_string_hub(&self) -> usize {
        self.string_hub
    }

    pub fn get_string_value_offset(&self) -> usize {
        self.string_value_offset
    }

    pub fn get_string_coder_offset(&self) -> usize {
        self.string_coder_offset
    }

    pub fn get_class_hub(&self) -> usize {
        self.class_hub
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::GraalVm25X64SerialProfile;

    #[test]
    fn instance_scan_ignores_incomplete_heap_words() {
        let profile = GraalVm25X64SerialProfile::new();
        for len in [0, 1, 4, 7] {
            let heap = ImageHeap::new(vec![0; len], 0, 0, &profile, 0, 0, 0);
            assert!(heap.find_instances_of_hub(0).is_empty());
        }
    }

    #[test]
    fn object_array_displacements_exclude_header_padding_and_adjacent_objects() {
        let profile = GraalVm25X64SerialProfile::new();
        let base = profile.get_array_base_offset();
        let mut bytes = vec![0; 96];
        let array = 16;
        let len = array + profile.get_array_length_offset();
        bytes[len..len + 4].copy_from_slice(&2u32.to_le_bytes());
        let start = array + base;
        for offset in [start + 4, start + 8] {
            bytes[offset..offset + 4].copy_from_slice(&8u32.to_le_bytes());
        }
        let heap = ImageHeap::new(bytes, 0, 0, &profile, 0, 0, 0);
        assert_eq!(heap.object_array_ref_at(array, base + 4), Some(64));
        for disp in [0, base - 4, base, base + 1, base + 8, usize::MAX] {
            assert_eq!(heap.object_array_ref_at(array, disp), None);
        }
        assert_eq!(heap.object_array_ref_at(usize::MAX, base), None);
        assert!(heap.read_object_array(usize::MAX).is_err());
    }
}
