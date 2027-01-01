use std::collections::HashMap;

use serde::{Deserialize, Serialize};

use crate::{DynamicHubInfo, ImageHeap, SvmResult};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StaticFieldsRegion {
    primitive_array_offset: Option<usize>,
    object_array_offset: Option<usize>,
    primitive_bytes: Vec<u8>,
    object_refs: Vec<Option<usize>>,
}

impl StaticFieldsRegion {
    pub fn discover(
        heap: &ImageHeap,
        static_fields_base_hub: Option<usize>,
        byte_array_hub: usize,
        object_array_hub: Option<usize>,
    ) -> SvmResult<Self> {
        let mut primitive_array_offset = None;
        let mut object_array_offset = None;
        let mut primitive_bytes = Vec::new();
        let mut object_refs = Vec::new();

        if let Some(hub) = static_fields_base_hub {
            for inst in heap.find_instances_of_hub(hub) {
                for field_off in (4..=24).step_by(4) {
                    if let Ok(Some(target)) = heap.read_ref_field(inst, field_off)
                        && let Ok(Some(target_hub)) = heap.read_object_hub(target)
                    {
                        if target_hub == byte_array_hub && primitive_array_offset.is_none() {
                            if let Ok(bytes) = heap.read_byte_array(target) {
                                primitive_array_offset = Some(target);
                                primitive_bytes = bytes.to_vec();
                            }
                        } else if Some(target_hub) == object_array_hub
                            && object_array_offset.is_none()
                            && let Ok(refs) = heap.read_object_array(target)
                        {
                            object_array_offset = Some(target);
                            object_refs = refs;
                        }
                    }
                }
                if primitive_array_offset.is_some() || object_array_offset.is_some() {
                    break;
                }
            }
        }

        Ok(Self {
            primitive_array_offset,
            object_array_offset,
            primitive_bytes,
            object_refs,
        })
    }

    /// A single-layer image can omit MultiLayeredStaticFieldsBase. Match the
    /// retained static field offsets against the exact classes of array entries.
    /// Several equally good arrays are insufficient evidence for a global base.
    pub(crate) fn recover_object_array(
        &mut self,
        heap: &ImageHeap,
        hubs: &[DynamicHubInfo],
        by_name: &HashMap<String, usize>,
    ) {
        if self.object_array_offset.is_some() {
            return;
        }
        let Some(&array_idx) = by_name.get("[Ljava.lang.Object;") else {
            return;
        };
        let mut slots: Vec<_> = hubs
            .iter()
            .flat_map(|hub| hub.get_reflected_fields())
            .filter(|field| field.is_static() && field.get_offset() > 0)
            .filter_map(|field| {
                let ty = &hubs[*by_name.get(field.get_type_name())?];
                (!ty.is_primitive() && ty.get_name() != "java.lang.Object")
                    .then_some((field.get_offset() as usize, ty.get_heap_offset()))
            })
            .collect();
        if slots.is_empty() {
            return;
        }
        slots.sort_unstable();
        slots.dedup();
        let array_hub = hubs[array_idx].get_heap_offset();
        if let Some(array) = Self::match_object_array(heap, array_hub, &slots)
            && let Ok(refs) = heap.read_object_array(array)
        {
            self.object_array_offset = Some(array);
            self.object_refs = refs;
        }
    }

    fn match_object_array(
        heap: &ImageHeap,
        array_hub: usize,
        slots: &[(usize, usize)],
    ) -> Option<usize> {
        let mut best = None;
        let mut best_score = 0;
        for array in heap.find_instances_of_hub(array_hub) {
            let score = slots
                .iter()
                .filter(|&&(disp, expected)| {
                    heap.object_array_ref_at(array, disp)
                        .and_then(|obj| heap.read_object_hub(obj).ok().flatten())
                        == Some(expected)
                })
                .count();
            if score > best_score {
                best = Some(array);
                best_score = score;
            } else if score == best_score {
                best = None;
            }
        }
        best
    }

    pub fn read_primitive_i32(&self, field_offset: usize) -> Option<i32> {
        let slice = self.primitive_bytes.get(field_offset..field_offset + 4)?;
        Some(i32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    }

    pub fn read_primitive_i64(&self, field_offset: usize) -> Option<i64> {
        let slice = self.primitive_bytes.get(field_offset..field_offset + 8)?;
        Some(i64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    }

    pub fn read_primitive_i8(&self, field_offset: usize) -> Option<i8> {
        self.primitive_bytes.get(field_offset).map(|&b| b as i8)
    }

    pub fn read_primitive_i16(&self, field_offset: usize) -> Option<i16> {
        let slice = self.primitive_bytes.get(field_offset..field_offset + 2)?;
        Some(i16::from_le_bytes([slice[0], slice[1]]))
    }

    pub fn read_object_ref(&self, field_offset: usize) -> Option<usize> {
        if !field_offset.is_multiple_of(4) {
            return None;
        }
        let idx = field_offset / 4;
        *self.object_refs.get(idx)?
    }

    pub fn get_primitive_array_offset(&self) -> Option<usize> {
        self.primitive_array_offset
    }

    pub fn get_object_array_offset(&self) -> Option<usize> {
        self.object_array_offset
    }

    pub fn get_primitive_bytes(&self) -> &[u8] {
        &self.primitive_bytes
    }

    pub fn get_object_refs(&self) -> &[Option<usize>] {
        &self.object_refs
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{GraalVm25X64SerialProfile, SvmLayoutProfile};

    #[test]
    fn static_base_needs_a_unique_match_by_offset_and_target_class() {
        let profile = GraalVm25X64SerialProfile::new();
        let encoding = ImageHeap::new(vec![], 0, 0x1000, &profile, 0, 0, 0);
        let mut bytes = vec![0; 256];
        let mut word = |at: usize, n: u32| bytes[at..at + 4].copy_from_slice(&n.to_le_bytes());
        let base = profile.get_array_base_offset();
        for array in [64, 96] {
            word(array, encoding.encode_hub_header_base(16));
            word(array + profile.get_array_length_offset(), 2);
            word(array + base, encoding.encode_compressed_ref(160));
        }
        word(96 + base + 4, encoding.encode_compressed_ref(192));
        word(160, encoding.encode_hub_header_base(24));
        word(192, encoding.encode_hub_header_base(32));
        let heap = ImageHeap::new(bytes, 0, 0x1000, &profile, 0, 0, 0);
        let locate =
            |slots: &[(usize, usize)]| StaticFieldsRegion::match_object_array(&heap, 16, slots);
        assert_eq!(locate(&[(base, 32)]), None);
        assert_eq!(locate(&[(base, 24)]), None);
        assert_eq!(locate(&[(base, 24), (base + 4, 32)]), Some(96));
    }
}
