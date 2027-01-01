use std::collections::{HashMap, HashSet};

use serde::{Deserialize, Serialize};

use crate::{CodeInfoData, DynamicHubInfo, HubKind, ImageHeap, SvmLayoutProfile};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReflectedFieldInfo {
    name: String,
    type_name: String,
    modifiers: u32,
    offset: i32,
}

impl ReflectedFieldInfo {
    pub(crate) fn rename_type(&mut self, rename: &impl Fn(&mut String)) {
        rename(&mut self.type_name);
    }

    pub fn new(name: String, type_name: String, modifiers: u32, offset: i32) -> Self {
        Self {
            name,
            type_name,
            modifiers,
            offset,
        }
    }

    pub fn is_static(&self) -> bool {
        (self.modifiers & 0x0008) != 0
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_type_name(&self) -> &str {
        &self.type_name
    }

    pub fn get_modifiers(&self) -> u32 {
        self.modifiers
    }

    pub fn get_offset(&self) -> i32 {
        self.offset
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumConstantInfo {
    name: String,
    ordinal: i32,
    heap_offset: usize,
}

impl EnumConstantInfo {
    pub fn new(name: String, ordinal: i32, heap_offset: usize) -> Self {
        Self {
            name,
            ordinal,
            heap_offset,
        }
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_ordinal(&self) -> i32 {
        self.ordinal
    }

    pub fn get_heap_offset(&self) -> usize {
        self.heap_offset
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct HeapFieldObservation {
    ref_class_names: Vec<String>,
    non_bool_byte: bool,
    seen_prim_nonzero: bool,
}

impl HeapFieldObservation {
    pub fn add_ref_class(&mut self, name: String) {
        if !self
            .ref_class_names
            .iter()
            .any(|existing| existing == &name)
        {
            self.ref_class_names.push(name);
        }
    }

    pub fn mark_non_bool_byte(&mut self) {
        self.non_bool_byte = true;
    }

    pub fn mark_prim_nonzero(&mut self) {
        self.seen_prim_nonzero = true;
    }

    pub fn get_ref_class_names(&self) -> &[String] {
        &self.ref_class_names
    }

    pub fn has_non_bool_byte(&self) -> bool {
        self.non_bool_byte
    }

    pub fn has_prim_nonzero(&self) -> bool {
        self.seen_prim_nonzero
    }
}

pub struct FieldMetaDecoder;

impl FieldMetaDecoder {
    pub fn decode_reference_maps(
        heap: &ImageHeap,
        hubs: &mut [DynamicHubInfo],
        hub_by_name: &HashMap<String, usize>,
        profile: &dyn SvmLayoutProfile,
    ) -> Option<usize> {
        let hub_off = profile.get_hub_offsets();
        let str_hub_off = hub_by_name
            .get("java.lang.String")
            .map(|&i| hubs[i].get_heap_offset())?;
        let al_hub_off = hub_by_name
            .get("java.util.ArrayList")
            .map(|&i| hubs[i].get_heap_offset());
        let hm_hub_off = hub_by_name
            .get("java.util.HashMap")
            .map(|&i| hubs[i].get_heap_offset());

        let mut candidate_rmi_offs = vec![hub_off.reference_map_index];
        for cand in [0x30usize, 0x34usize] {
            if !candidate_rmi_offs.contains(&cand) {
                candidate_rmi_offs.push(cand);
            }
        }

        let byte_arr_hub = heap.get_byte_array_hub();
        let mask = heap.hub_header_mask();
        let target_bh = heap.encode_hub_header_base(byte_arr_hub);
        let bytes = heap.get_bytes();
        let limit = bytes.len().saturating_sub(8);

        let mut resolved: Option<(usize, usize)> = None;

        for rmi_off in candidate_rmi_offs {
            let Ok(s_rmi) = heap.read_i32(str_hub_off + rmi_off) else {
                continue;
            };
            if s_rmi < 0 || s_rmi % 4 != 0 {
                continue;
            }
            let al_rmi = al_hub_off.and_then(|o| heap.read_i32(o + rmi_off).ok());
            if let Some(v) = al_rmi
                && (v < 0 || v % 4 != 0)
            {
                continue;
            }
            let hm_rmi = hm_hub_off.and_then(|o| heap.read_i32(o + rmi_off).ok());
            if let Some(v) = hm_rmi
                && (v < 0 || v % 4 != 0)
            {
                continue;
            }

            let mut max_rmi = 0usize;
            for hub in hubs.iter() {
                if let Ok(v) = heap.read_i32(hub.get_heap_offset() + rmi_off)
                    && v >= 0
                {
                    max_rmi = max_rmi.max(v as usize);
                }
            }

            let mut off = 0usize;
            while off <= limit {
                let hdr = u32::from_le_bytes([
                    bytes[off],
                    bytes[off + 1],
                    bytes[off + 2],
                    bytes[off + 3],
                ]);
                if (hdr & mask) == target_bh {
                    let blen = u32::from_le_bytes([
                        bytes[off + 4],
                        bytes[off + 5],
                        bytes[off + 6],
                        bytes[off + 7],
                    ]) as usize;
                    if blen >= max_rmi + 4 && blen < 10_000_000 && off + 8 + blen <= bytes.len() {
                        let raw = &bytes[off + 8..off + 8 + blen];
                        if Self::matches_refmap_anchors(raw, s_rmi as usize, al_rmi, hm_rmi) {
                            resolved = Some((rmi_off, off));
                            break;
                        }
                    }
                }
                off += 8;
            }
            if resolved.is_some() {
                break;
            }
        }

        let (rmi_off, arr_off) = resolved?;
        let raw = heap.read_byte_array(arr_off).ok()?;

        for hub in hubs.iter_mut() {
            let h_off = hub.get_heap_offset();
            let rmi = heap.read_i32(h_off + rmi_off).unwrap_or(-1);
            let mon = heap.read_u16(h_off + hub_off.monitor_offset).unwrap_or(0);
            hub.set_reference_map_index(rmi);
            hub.set_monitor_offset(mon);
            if rmi >= 0 {
                let refs = Self::decode_ref_offsets_at(raw, rmi as usize, mon);
                hub.set_reference_offsets(refs, true);
            }
        }

        Some(arr_off)
    }

    pub fn decode_reflection_fields(
        heap: &ImageHeap,
        hubs: &mut [DynamicHubInfo],
        hub_by_name: &HashMap<String, usize>,
        code_info: &CodeInfoData,
        profile: &dyn SvmLayoutProfile,
    ) {
        let Some(&rme_idx) = hub_by_name.get("com.oracle.svm.core.code.RuntimeMetadataEncoding")
        else {
            return;
        };
        let rme_hub_off = hubs[rme_idx].get_heap_offset();
        let Some(rme_inst) = heap.find_instances_of_hub(rme_hub_off).into_iter().next() else {
            return;
        };
        let Ok(Some(enc_arr_off)) = heap.read_ref_field(rme_inst, 4) else {
            return;
        };
        let Ok(enc_bytes) = heap.read_byte_array(enc_arr_off) else {
            return;
        };

        let refl_meta_hub_off = hub_by_name
            .get("com.oracle.svm.core.hub.DynamicHub$ReflectionMetadata")
            .map(|&i| hubs[i].get_heap_offset());
        let comp_off = profile.get_companion_offsets();
        let class_names = code_info.get_class_names();
        let member_names = code_info.get_member_names();

        for hub in hubs.iter_mut() {
            let Some(comp) = hub.get_companion_offset() else {
                continue;
            };
            let Ok(Some(rm_obj)) = heap.read_ref_field(comp, comp_off.reflection_metadata) else {
                continue;
            };
            if let Some(expected_rm_hub) = refl_meta_hub_off
                && heap.read_object_hub(rm_obj).ok().flatten() != Some(expected_rm_hub)
            {
                continue;
            }
            let Ok(fields_idx) = heap.read_i32(rm_obj + 4) else {
                continue;
            };
            if fields_idx < 0 || (fields_idx as usize) >= enc_bytes.len() {
                continue;
            }
            let decoded = Self::parse_reflection_field_list(
                enc_bytes,
                fields_idx as usize,
                class_names,
                member_names,
            );
            if !decoded.is_empty() {
                hub.set_reflected_fields(decoded);
            }
        }
    }

    pub fn decode_enum_constants(heap: &ImageHeap, hubs: &mut [DynamicHubInfo]) {
        let mut unresolved_hdr_to_idx: HashMap<u32, usize> = HashMap::new();

        for (hub_idx, hub) in hubs.iter_mut().enumerate() {
            if hub.get_super_name() != Some("java.lang.Enum") {
                continue;
            }
            let hub_off = hub.get_heap_offset();
            let mut entries: Vec<EnumConstantInfo> = Vec::new();

            if let Some(ec_off) = hub.get_enum_constants_offset()
                && let Ok(Some(ec_hub)) = heap.read_object_hub(ec_off)
                && ec_hub != hub_off
                && let Ok(refs) = heap.read_object_array(ec_off)
            {
                let mut all_match = !refs.is_empty();
                let mut tmp = Vec::with_capacity(refs.len());
                for (idx, r_opt) in refs.into_iter().enumerate() {
                    let Some(inst_off) = r_opt else {
                        all_match = false;
                        break;
                    };
                    if heap.read_object_hub(inst_off).ok().flatten() != Some(hub_off) {
                        all_match = false;
                        break;
                    }
                    let Some(name) = heap
                        .read_ref_field(inst_off, 4)
                        .ok()
                        .flatten()
                        .and_then(|s| heap.read_java_string(s))
                    else {
                        all_match = false;
                        break;
                    };
                    let ordinal = heap.read_i32(inst_off + 8).unwrap_or(idx as i32);
                    tmp.push(EnumConstantInfo::new(name, ordinal, inst_off));
                }
                if all_match {
                    entries = tmp;
                }
            }

            if !entries.is_empty() {
                hub.set_enum_constants(entries);
            } else {
                unresolved_hdr_to_idx.insert(heap.encode_hub_header_base(hub_off), hub_idx);
            }
        }

        if unresolved_hdr_to_idx.is_empty() {
            return;
        }

        let mut found_by_idx: HashMap<usize, Vec<EnumConstantInfo>> = HashMap::new();
        let bytes = heap.get_bytes();
        let mask = heap.hub_header_mask();
        let limit = bytes.len().saturating_sub(8);
        let mut off = 0usize;
        while off <= limit {
            let hdr =
                u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
            if let Some(&hub_idx) = unresolved_hdr_to_idx.get(&(hdr & mask))
                && let Some(name) = heap
                    .read_ref_field(off, 4)
                    .ok()
                    .flatten()
                    .and_then(|s| heap.read_java_string(s))
            {
                let ordinal = heap.read_i32(off + 8).unwrap_or(0);
                found_by_idx
                    .entry(hub_idx)
                    .or_default()
                    .push(EnumConstantInfo::new(name, ordinal, off));
            }
            off += 8;
        }

        for (hub_idx, mut entries) in found_by_idx {
            entries.sort_by_key(|e| (e.get_ordinal(), e.get_heap_offset()));
            entries.dedup_by(|a, b| a.get_name() == b.get_name());
            if !entries.is_empty() {
                hubs[hub_idx].set_enum_constants(entries);
            }
        }
    }

    pub fn sample_heap_instance_fields(
        heap: &ImageHeap,
        hubs: &[DynamicHubInfo],
        hub_by_offset: &HashMap<usize, usize>,
        target_hub_offsets: &HashSet<usize>,
    ) -> HashMap<(usize, usize), HeapFieldObservation> {
        let mut target_hdr_to_idx: HashMap<u32, usize> =
            HashMap::with_capacity(target_hub_offsets.len());
        let mut target_ref_sets: HashMap<usize, HashSet<usize>> = HashMap::new();
        for &h_off in target_hub_offsets {
            if let Some(&idx) = hub_by_offset.get(&h_off) {
                let hub = &hubs[idx];
                if matches!(
                    hub.get_layout_encoding().decode_kind(),
                    HubKind::PureInstance { .. }
                ) {
                    target_hdr_to_idx.insert(heap.encode_hub_header_base(h_off), idx);
                    target_ref_sets
                        .insert(idx, hub.get_reference_offsets().iter().copied().collect());
                }
            }
        }

        let mut observations: HashMap<(usize, usize), HeapFieldObservation> = HashMap::new();
        if target_hdr_to_idx.is_empty() {
            return observations;
        }

        let bytes = heap.get_bytes();
        let mask = heap.hub_header_mask();
        let limit = bytes.len().saturating_sub(8);
        let mut off = 0usize;

        while off <= limit {
            let hdr =
                u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
            if let Some(&hub_idx) = target_hdr_to_idx.get(&(hdr & mask)) {
                let hub = &hubs[hub_idx];
                let h_off = hub.get_heap_offset();
                if let HubKind::PureInstance { instance_size } =
                    hub.get_layout_encoding().decode_kind()
                {
                    let size = (instance_size as usize).min(bytes.len().saturating_sub(off));
                    if size >= 8 {
                        for &ref_off in hub.get_reference_offsets() {
                            if ref_off + 4 <= size
                                && let Ok(Some(child_off)) = heap.read_ref_field(off, ref_off)
                                && let Ok(Some(child_hub_off)) = heap.read_object_hub(child_off)
                                && let Some(&child_idx) = hub_by_offset.get(&child_hub_off)
                            {
                                let child_name = hubs[child_idx].get_name().to_string();
                                observations
                                    .entry((h_off, ref_off))
                                    .or_default()
                                    .add_ref_class(child_name);
                            }
                        }

                        let ref_set = &target_ref_sets[&hub_idx];
                        let mon = hub.get_monitor_offset() as usize;
                        for byte_off in 4..size {
                            let aligned4 = byte_off & !3;
                            if ref_set.contains(&aligned4) || (mon != 0 && aligned4 == mon) {
                                continue;
                            }
                            let b = bytes[off + byte_off];
                            if b != 0 {
                                let obs = observations.entry((h_off, byte_off)).or_default();
                                obs.mark_prim_nonzero();
                                if b > 1 {
                                    obs.mark_non_bool_byte();
                                }
                            }
                        }
                    }
                }
            }
            off += 8;
        }

        observations
    }

    fn matches_refmap_anchors(
        raw: &[u8],
        str_rmi: usize,
        al_rmi: Option<i32>,
        hm_rmi: Option<i32>,
    ) -> bool {
        if str_rmi + 12 > raw.len() {
            return false;
        }
        let sn = u32::from_le_bytes([
            raw[str_rmi],
            raw[str_rmi + 1],
            raw[str_rmi + 2],
            raw[str_rmi + 3],
        ]);
        if sn != 1 {
            return false;
        }
        let so = i32::from_le_bytes([
            raw[str_rmi + 4],
            raw[str_rmi + 5],
            raw[str_rmi + 6],
            raw[str_rmi + 7],
        ]);
        let sc = u32::from_le_bytes([
            raw[str_rmi + 8],
            raw[str_rmi + 9],
            raw[str_rmi + 10],
            raw[str_rmi + 11],
        ]);
        if so != 4 || sc != 1 {
            return false;
        }

        if let Some(v) = al_rmi {
            let idx = v as usize;
            if idx + 12 > raw.len() {
                return false;
            }
            let an = u32::from_le_bytes([raw[idx], raw[idx + 1], raw[idx + 2], raw[idx + 3]]);
            if !(1..=4).contains(&an) || idx + 4 + (an as usize) * 8 > raw.len() {
                return false;
            }
            let ao = i32::from_le_bytes([raw[idx + 4], raw[idx + 5], raw[idx + 6], raw[idx + 7]]);
            let ac = u32::from_le_bytes([raw[idx + 8], raw[idx + 9], raw[idx + 10], raw[idx + 11]]);
            if ao != 8 || ac != 1 {
                return false;
            }
        }

        if let Some(v) = hm_rmi {
            let idx = v as usize;
            if idx + 12 > raw.len() {
                return false;
            }
            let hn = u32::from_le_bytes([raw[idx], raw[idx + 1], raw[idx + 2], raw[idx + 3]]);
            if !(1..=8).contains(&hn) || idx + 4 + (hn as usize) * 8 > raw.len() {
                return false;
            }
            let ho = i32::from_le_bytes([raw[idx + 4], raw[idx + 5], raw[idx + 6], raw[idx + 7]]);
            if ho != 4 {
                return false;
            }
        }

        true
    }

    fn decode_ref_offsets_at(raw: &[u8], rmi: usize, monitor_offset: u16) -> Vec<usize> {
        if rmi + 4 > raw.len() {
            return Vec::new();
        }
        let n = u32::from_le_bytes([raw[rmi], raw[rmi + 1], raw[rmi + 2], raw[rmi + 3]]) as usize;
        if n > 2048 || rmi + 4 + n * 8 > raw.len() {
            return Vec::new();
        }
        let mon = monitor_offset as usize;
        let mut offsets = Vec::new();
        for i in 0..n {
            let p = rmi + 4 + i * 8;
            let base = i32::from_le_bytes([raw[p], raw[p + 1], raw[p + 2], raw[p + 3]]);
            let cnt = u32::from_le_bytes([raw[p + 4], raw[p + 5], raw[p + 6], raw[p + 7]]) as usize;
            if base < 4 || cnt > 4096 {
                continue;
            }
            for k in 0..cnt {
                let fo = (base as usize) + k * 4;
                if mon == 0 || fo != mon {
                    offsets.push(fo);
                }
            }
        }
        offsets.sort_unstable();
        offsets.dedup();
        offsets
    }

    fn parse_reflection_field_list(
        buf: &[u8],
        start_pos: usize,
        class_names: &[String],
        member_names: &[String],
    ) -> Vec<ReflectedFieldInfo> {
        let mut pos = start_pos;
        let Some(raw_cnt) = Self::read_sv(buf, &mut pos) else {
            return Vec::new();
        };
        if raw_cnt <= 0 || raw_cnt > 4096 {
            return Vec::new();
        }

        let mut out = Vec::with_capacity(raw_cnt as usize);
        for _ in 0..raw_cnt {
            let Some(mods_u64) = Self::read_uv(buf, &mut pos) else {
                break;
            };
            let mods_u32 = mods_u64 as u32;
            let is_complete = (mods_u32 & 0x8000_0000) != 0;
            let java_mods = mods_u32 & 0xFFFF;

            let Some(cond_cnt) = Self::read_uv(buf, &mut pos) else {
                break;
            };
            if cond_cnt != 0 {
                break;
            }

            let Some(name_idx) = Self::read_sv(buf, &mut pos) else {
                break;
            };
            let Some(type_idx) = Self::read_sv(buf, &mut pos) else {
                break;
            };

            let name = if name_idx >= 0 {
                member_names.get(name_idx as usize).cloned()
            } else {
                None
            };
            let type_name = if type_idx >= 0 {
                class_names.get(type_idx as usize).cloned()
            } else {
                None
            };

            let mut offset = -1i32;
            if is_complete {
                if pos >= buf.len() {
                    break;
                }
                pos += 1;
                if Self::read_sv(buf, &mut pos).is_none() {
                    break;
                }
                let Some(ann_len) = Self::read_uv(buf, &mut pos) else {
                    break;
                };
                if ann_len != u64::MAX {
                    if ann_len > 1_048_576 || pos + (ann_len as usize) > buf.len() {
                        break;
                    }
                    pos += ann_len as usize;
                }
                let Some(tann_len) = Self::read_uv(buf, &mut pos) else {
                    break;
                };
                if tann_len != u64::MAX {
                    if tann_len > 1_048_576 || pos + (tann_len as usize) > buf.len() {
                        break;
                    }
                    pos += tann_len as usize;
                }
                let Some(off_sv) = Self::read_sv(buf, &mut pos) else {
                    break;
                };
                offset = off_sv as i32;
                if Self::read_sv(buf, &mut pos).is_none() {
                    break;
                }
            }

            if let (Some(n), Some(t)) = (name, type_name)
                && !n.is_empty()
                && !t.is_empty()
            {
                out.push(ReflectedFieldInfo::new(n, t, java_mods, offset));
            }
        }
        out
    }

    fn read_uv(buf: &[u8], pos: &mut usize) -> Option<u64> {
        let first = *buf.get(*pos)? as u64;
        *pos += 1;
        if first < 192 {
            return Some(first);
        }
        let mut val = first;
        let mut shift = 6u32;
        for step in 1..12 {
            let b = *buf.get(*pos)? as u64;
            *pos += 1;
            val = val.wrapping_add(b.wrapping_shl(shift));
            if b < 192 || step == 11 {
                return Some(val);
            }
            shift += 6;
        }
        Some(val)
    }

    fn read_sv(buf: &[u8], pos: &mut usize) -> Option<i64> {
        let u = Self::read_uv(buf, pos)?;
        let signed = ((u >> 1) as i64) ^ -((u & 1) as i64);
        Some(signed)
    }
}
