use std::collections::HashMap;

use g2b_binary::FunctionBounds;
use serde::{Deserialize, Serialize};

use crate::{ImageHeap, SvmError, SvmLayoutProfile, SvmResult};

const FRAME_SIZE_METHOD_START: i64 = 1;
const FRAME_SIZE_ENTRY_POINT: i64 = 2;
const FRAME_SIZE_STATUS_MASK: i64 = 7;

const FS_MEM_SIZE: [usize; 4] = [0, 1, 2, 4];
const EX_MEM_SIZE: [usize; 4] = [0, 1, 2, 4];
const RM_MEM_SIZE: [usize; 4] = [0, 0, 2, 4];
const FI_MEM_SIZE: [usize; 4] = [0, 4, 4, 4];

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MethodTableEntry {
    class_name: String,
    method_name: String,
    signature: Option<String>,
    modifiers: Option<u16>,
}

impl MethodTableEntry {
    pub fn new(
        class_name: String,
        method_name: String,
        signature: Option<String>,
        modifiers: Option<u16>,
    ) -> Self {
        Self {
            class_name,
            method_name,
            signature,
            modifiers,
        }
    }

    pub fn get_class_name(&self) -> &str {
        &self.class_name
    }

    pub fn get_method_name(&self) -> &str {
        &self.method_name
    }

    pub fn get_signature(&self) -> Option<&str> {
        self.signature.as_deref()
    }

    pub fn get_modifiers(&self) -> Option<u16> {
        self.modifiers
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrameEntry {
    class_name: String,
    method_name: String,
    source_line: i32,
    bci: i32,
    during_call: bool,
    rethrow_exception: bool,
}

impl FrameEntry {
    pub fn new(
        class_name: String,
        method_name: String,
        source_line: i32,
        bci: i32,
        during_call: bool,
        rethrow_exception: bool,
    ) -> Self {
        Self {
            class_name,
            method_name,
            source_line,
            bci,
            during_call,
            rethrow_exception,
        }
    }

    pub fn get_class_name(&self) -> &str {
        &self.class_name
    }

    pub fn get_method_name(&self) -> &str {
        &self.method_name
    }

    pub fn get_source_line(&self) -> i32 {
        self.source_line
    }

    pub fn get_bci(&self) -> i32 {
        self.bci
    }

    pub fn is_during_call(&self) -> bool {
        self.during_call
    }

    pub fn is_rethrow_exception(&self) -> bool {
        self.rethrow_exception
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SafepointEntry {
    va: u64,
    code_offset: u64,
    exception_handler_va: Option<u64>,
    is_default_info: bool,
    is_deopt_entry: bool,
    frames: Vec<FrameEntry>,
}

impl SafepointEntry {
    pub fn new(
        va: u64,
        code_offset: u64,
        exception_handler_va: Option<u64>,
        is_default_info: bool,
        is_deopt_entry: bool,
        frames: Vec<FrameEntry>,
    ) -> Self {
        Self {
            va,
            code_offset,
            exception_handler_va,
            is_default_info,
            is_deopt_entry,
            frames,
        }
    }

    pub fn get_va(&self) -> u64 {
        self.va
    }

    pub fn get_code_offset(&self) -> u64 {
        self.code_offset
    }

    pub fn get_exception_handler_va(&self) -> Option<u64> {
        self.exception_handler_va
    }

    pub fn is_default_info(&self) -> bool {
        self.is_default_info
    }

    pub fn is_deopt_entry(&self) -> bool {
        self.is_deopt_entry
    }

    pub fn get_frames(&self) -> &[FrameEntry] {
        &self.frames
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompiledMethod {
    start_va: u64,
    end_va: u64,
    class_name: String,
    method_name: String,
    frame_size: u32,
    is_entry_point: bool,
    safepoints: Vec<SafepointEntry>,
}

impl CompiledMethod {
    pub fn new(
        start_va: u64,
        end_va: u64,
        class_name: String,
        method_name: String,
        frame_size: u32,
        is_entry_point: bool,
        safepoints: Vec<SafepointEntry>,
    ) -> Self {
        Self {
            start_va,
            end_va,
            class_name,
            method_name,
            frame_size,
            is_entry_point,
            safepoints,
        }
    }

    pub fn get_qualified_name(&self) -> String {
        format!("{}.{}", self.class_name, self.method_name)
    }

    pub fn get_start_va(&self) -> u64 {
        self.start_va
    }

    pub fn get_end_va(&self) -> u64 {
        self.end_va
    }

    pub fn get_class_name(&self) -> &str {
        &self.class_name
    }

    pub fn get_method_name(&self) -> &str {
        &self.method_name
    }

    pub fn get_frame_size(&self) -> u32 {
        self.frame_size
    }

    pub fn is_entry_point(&self) -> bool {
        self.is_entry_point
    }

    pub fn get_safepoints(&self) -> &[SafepointEntry] {
        &self.safepoints
    }
}

#[derive(Clone)]
pub struct CodeInfoData {
    code_start: u64,
    code_size: u64,
    object_constants: Vec<Option<usize>>,
    class_names: Vec<String>,
    member_names: Vec<String>,
    methods: Vec<CompiledMethod>,
    by_start_va: HashMap<u64, usize>,
}

impl CodeInfoData {
    pub(crate) fn rename_classes(&mut self, rename: &impl Fn(&mut String)) {
        for name in &mut self.class_names {
            rename(name);
        }
        for method in &mut self.methods {
            rename(&mut method.class_name);
            for frame in method.safepoints.iter_mut().flat_map(|sp| &mut sp.frames) {
                rename(&mut frame.class_name);
            }
        }
    }

    pub fn decode(
        heap: &ImageHeap,
        image_code_info_offset: usize,
        profile: &dyn SvmLayoutProfile,
        hub_names: &HashMap<usize, String>,
        pdata_bounds: &[FunctionBounds],
    ) -> SvmResult<Self> {
        let offsets = profile.get_image_code_info_offsets();
        let code_start = heap.read_u64(image_code_info_offset + offsets.code_start)?;
        let code_size = heap.read_u64(image_code_info_offset + offsets.code_size)?;
        let first_method_id =
            heap.read_i32(image_code_info_offset + offsets.method_table_first_id)?;

        let ci_index_off = heap
            .read_ref_field(image_code_info_offset, offsets.code_info_index)?
            .ok_or_else(|| SvmError::CorruptMetadata("missing codeInfoIndex".into()))?;
        let ci_enc_off = heap
            .read_ref_field(image_code_info_offset, offsets.code_info_encodings)?
            .ok_or_else(|| SvmError::CorruptMetadata("missing codeInfoEncodings".into()))?;
        let fi_enc_off = heap
            .read_ref_field(image_code_info_offset, offsets.frame_info_encodings)?
            .ok_or_else(|| SvmError::CorruptMetadata("missing frameInfoEncodings".into()))?;
        let classes_off = heap
            .read_ref_field(image_code_info_offset, offsets.classes)?
            .ok_or_else(|| SvmError::CorruptMetadata("missing classes array".into()))?;
        let names_off = heap
            .read_ref_field(image_code_info_offset, offsets.member_names)?
            .ok_or_else(|| SvmError::CorruptMetadata("missing memberNames array".into()))?;
        let other_off = heap.read_ref_field(image_code_info_offset, offsets.other_strings)?;
        let obj_const_off =
            heap.read_ref_field(image_code_info_offset, offsets.object_constants)?;
        let method_table_off = heap
            .read_ref_field(image_code_info_offset, offsets.method_table)?
            .ok_or_else(|| SvmError::CorruptMetadata("missing methodTable".into()))?;

        let ci_index = heap.read_byte_array(ci_index_off)?;
        let ci_enc = heap.read_byte_array(ci_enc_off)?;
        let fi_enc = heap.read_byte_array(fi_enc_off)?;
        let method_table_bytes = heap.read_byte_array(method_table_off)?;

        let class_refs = heap.read_object_array(classes_off)?;
        let class_names: Vec<String> = class_refs
            .iter()
            .map(|opt| {
                opt.and_then(|off| hub_names.get(&off).cloned())
                    .unwrap_or_default()
            })
            .collect();

        let name_refs = heap.read_object_array(names_off)?;
        let member_names: Vec<String> = name_refs
            .iter()
            .map(|opt| {
                opt.and_then(|off| heap.read_java_string(off))
                    .unwrap_or_default()
            })
            .collect();

        let other_strings: Vec<String> = match other_off {
            Some(off) => heap
                .read_object_array(off)?
                .iter()
                .map(|o| o.and_then(|s| heap.read_java_string(s)).unwrap_or_default())
                .collect(),
            None => Vec::new(),
        };

        let object_constants = match obj_const_off {
            Some(off) => heap.read_object_array(off)?,
            None => Vec::new(),
        };

        let class_idx_size = if class_names.len() <= 65535 { 2 } else { 4 };
        let name_idx_size = if member_names.len() <= 65535 { 2 } else { 4 };
        let other_idx_size = if other_strings.len() <= 65535 { 2 } else { 4 };
        let base_stride = class_idx_size + name_idx_size;
        let full_stride = base_stride + other_idx_size + 2;
        let has_full_metadata =
            !other_strings.is_empty() && method_table_bytes.len() % full_stride == 0 && {
                let test_count = method_table_bytes.len() / full_stride;
                test_count > 0
                    && Self::check_method_table_stride(
                        method_table_bytes,
                        full_stride,
                        class_idx_size,
                        name_idx_size,
                        class_names.len(),
                        member_names.len(),
                    )
                    && !Self::check_method_table_stride(
                        method_table_bytes,
                        base_stride,
                        class_idx_size,
                        name_idx_size,
                        class_names.len(),
                        member_names.len(),
                    )
            };
        let entry_stride = if has_full_metadata {
            full_stride
        } else {
            base_stride
        };

        let pdata_starts: std::collections::HashSet<u64> =
            pdata_bounds.iter().map(|b| b.get_start_va()).collect();

        let gran = profile.get_code_info_index_granularity();
        let num_buckets = ci_index.len() / 4;

        let mut method_starts: Vec<(u64, u32, bool, String, String)> = Vec::new();
        let mut all_safepoints: Vec<SafepointEntry> = Vec::new();
        let mut seen_method_vas: HashMap<u64, usize> = HashMap::new();

        for g in 0..num_buckets {
            let mut ip = (g as u64) * gran;
            let limit_ip = ((g + 1) as u64) * gran;
            let mut off = u32::from_le_bytes([
                ci_index[g * 4],
                ci_index[g * 4 + 1],
                ci_index[g * 4 + 2],
                ci_index[g * 4 + 3],
            ]) as usize;
            let mut encoded_frame_size: i64 = 0;

            while ip < limit_ip && off + 2 <= ci_enc.len() {
                let flags = ci_enc[off];
                let delta = ci_enc[off + 1];
                let fs_t = (flags & 3) as usize;
                let ex_t = ((flags >> 2) & 3) as usize;
                let rm_t = ((flags >> 4) & 3) as usize;
                let fi_t = ((flags >> 6) & 3) as usize;

                let mut p = off + 2;
                if p + FS_MEM_SIZE[fs_t] + EX_MEM_SIZE[ex_t] + RM_MEM_SIZE[rm_t] + FI_MEM_SIZE[fi_t]
                    > ci_enc.len()
                {
                    break;
                }

                let fs_delta: i64 = match fs_t {
                    1 => ci_enc[p] as i8 as i64,
                    2 => i16::from_le_bytes([ci_enc[p], ci_enc[p + 1]]) as i64,
                    3 => {
                        i32::from_le_bytes([ci_enc[p], ci_enc[p + 1], ci_enc[p + 2], ci_enc[p + 3]])
                            as i64
                    }
                    _ => 0,
                };
                if fs_t != 0 {
                    encoded_frame_size += fs_delta;
                }
                p += FS_MEM_SIZE[fs_t];

                let ex_delta: i64 = match ex_t {
                    1 => ci_enc[p] as i8 as i64,
                    2 => i16::from_le_bytes([ci_enc[p], ci_enc[p + 1]]) as i64,
                    3 => {
                        i32::from_le_bytes([ci_enc[p], ci_enc[p + 1], ci_enc[p + 2], ci_enc[p + 3]])
                            as i64
                    }
                    _ => 0,
                };
                p += EX_MEM_SIZE[ex_t];
                p += RM_MEM_SIZE[rm_t];

                let fi_idx: Option<i32> = if fi_t != 0 {
                    Some(i32::from_le_bytes([
                        ci_enc[p],
                        ci_enc[p + 1],
                        ci_enc[p + 2],
                        ci_enc[p + 3],
                    ]))
                } else {
                    None
                };
                p += FI_MEM_SIZE[fi_t];

                let va = code_start + ip;
                let ex_va = if ex_t != 0 && ex_delta != 0 {
                    va.checked_add_signed(ex_delta)
                } else {
                    None
                };

                let is_method_start_flag =
                    (encoded_frame_size & FRAME_SIZE_METHOD_START) != 0 && fs_t != 0;
                let is_pdata_start = pdata_starts.contains(&va);
                let is_default_info = fi_t == 3;
                let is_deopt = fi_t == 1;

                if (is_method_start_flag || is_pdata_start)
                    && !seen_method_vas.contains_key(&va)
                    && let Some(idx) = fi_idx.filter(|&i| i >= 0)
                    && let Some((cls_name, m_name)) = Self::decode_root_frame_names(
                        fi_enc,
                        idx as usize,
                        first_method_id,
                        method_table_bytes,
                        entry_stride,
                        class_idx_size,
                        name_idx_size,
                        &class_names,
                        &member_names,
                    )
                {
                    let frame_bytes = (encoded_frame_size & !FRAME_SIZE_STATUS_MASK).max(0) as u32;
                    let is_ep = (encoded_frame_size & FRAME_SIZE_ENTRY_POINT) != 0;
                    let m_idx = method_starts.len();
                    seen_method_vas.insert(va, m_idx);
                    method_starts.push((va, frame_bytes, is_ep, cls_name, m_name));
                }

                if ex_va.is_some() {
                    all_safepoints.push(SafepointEntry::new(
                        va,
                        ip,
                        ex_va,
                        is_default_info,
                        is_deopt,
                        Vec::new(),
                    ));
                }

                if delta == 0 {
                    break;
                }
                ip += delta as u64;
                off = p;
            }
        }

        method_starts.sort_by_key(|m| m.0);
        all_safepoints.sort_by_key(|s| s.get_va());

        let mut methods = Vec::with_capacity(method_starts.len());
        let mut by_start_va = HashMap::with_capacity(method_starts.len());
        let mut sp_cursor = 0usize;

        for i in 0..method_starts.len() {
            let (start_va, frame_size, is_entry_point, ref class_name, ref method_name) =
                method_starts[i];
            let next_start = if i + 1 < method_starts.len() {
                method_starts[i + 1].0
            } else {
                code_start + code_size
            };
            let pdata_end = Self::lookup_pdata_end(pdata_bounds, start_va);
            let end_va = match pdata_end {
                Some(pe) if pe > start_va && pe <= next_start => pe,
                _ => next_start,
            };

            while sp_cursor < all_safepoints.len() && all_safepoints[sp_cursor].get_va() < start_va
            {
                sp_cursor += 1;
            }
            let mut method_sps = Vec::new();
            let mut k = sp_cursor;
            while k < all_safepoints.len() && all_safepoints[k].get_va() < end_va {
                method_sps.push(all_safepoints[k].clone());
                k += 1;
            }

            by_start_va.insert(start_va, methods.len());
            methods.push(CompiledMethod::new(
                start_va,
                end_va,
                class_name.clone(),
                method_name.clone(),
                frame_size,
                is_entry_point,
                method_sps,
            ));
        }

        Ok(Self {
            code_start,
            code_size,
            object_constants,
            class_names,
            member_names,
            methods,
            by_start_va,
        })
    }

    pub fn find_method_at(&self, va: u64) -> Option<&CompiledMethod> {
        if let Some(&idx) = self.by_start_va.get(&va) {
            return Some(&self.methods[idx]);
        }
        let idx = self
            .methods
            .binary_search_by(|m| {
                if va < m.get_start_va() {
                    std::cmp::Ordering::Greater
                } else if va >= m.get_end_va() {
                    std::cmp::Ordering::Less
                } else {
                    std::cmp::Ordering::Equal
                }
            })
            .ok()?;
        Some(&self.methods[idx])
    }

    pub fn get_methods_for_class(&self, class_name: &str) -> Vec<&CompiledMethod> {
        self.methods
            .iter()
            .filter(|m| m.get_class_name() == class_name)
            .collect()
    }

    fn lookup_pdata_end(bounds: &[FunctionBounds], start_va: u64) -> Option<u64> {
        let idx = bounds
            .binary_search_by_key(&start_va, |b| b.get_start_va())
            .ok()?;
        Some(bounds[idx].get_end_va())
    }

    fn check_method_table_stride(
        table: &[u8],
        stride: usize,
        class_idx_size: usize,
        name_idx_size: usize,
        num_classes: usize,
        num_names: usize,
    ) -> bool {
        let sample = (table.len() / stride).min(64);
        for i in 0..sample {
            let base = i * stride;
            let cidx = Self::read_idx(table, base, class_idx_size);
            let nidx = Self::read_idx(table, base + class_idx_size, name_idx_size);
            if cidx >= num_classes || nidx >= num_names {
                return false;
            }
        }
        sample > 0
    }

    fn read_idx(buf: &[u8], off: usize, size: usize) -> usize {
        if size == 2 {
            u16::from_le_bytes([buf[off], buf[off + 1]]) as usize
        } else {
            u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]]) as usize
        }
    }

    fn read_uv(buf: &[u8], pos: &mut usize) -> Option<u64> {
        let b0 = *buf.get(*pos)? as u64;
        *pos += 1;
        if b0 < 192 {
            return Some(b0);
        }
        let mut val = b0;
        let mut shift = 6u32;
        for step in 2..=11 {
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

    #[allow(clippy::too_many_arguments)]
    fn decode_root_frame_names(
        fi_enc: &[u8],
        start_pos: usize,
        first_method_id: i32,
        method_table: &[u8],
        stride: usize,
        class_idx_size: usize,
        name_idx_size: usize,
        class_names: &[String],
        member_names: &[String],
    ) -> Option<(String, String)> {
        let mut pos = start_pos;
        let first_val = Self::read_sv(fi_enc, &mut pos)?;
        if first_val == -1 {
            return None;
        }

        let mut is_first = true;
        let mut is_done = false;
        let mut successor_idx: i64 = -1;
        let mut guard = 0usize;
        let mut last_raw_method_id: Option<i64> = None;

        while !is_done && guard < 64 {
            guard += 1;
            let mut saved_pos: Option<usize> = None;
            if successor_idx >= 0 {
                saved_pos = Some(pos);
                pos = successor_idx as usize;
            }

            let val = if is_first {
                first_val
            } else {
                match Self::read_sv(fi_enc, &mut pos) {
                    Some(v) => v,
                    None => break,
                }
            };

            let (raw_method_id, line_enc) = if val < 0 {
                let shared_idx = (-(val + 2)) as usize;
                let ret_pos = pos;
                pos = shared_idx;
                let Some(mid) = Self::read_sv(fi_enc, &mut pos) else {
                    break;
                };
                let Some(line_v) = Self::read_sv(fi_enc, &mut pos) else {
                    break;
                };
                let Some(bci_v) = Self::read_sv(fi_enc, &mut pos) else {
                    break;
                };
                successor_idx = if bci_v < 0 {
                    Self::read_sv(fi_enc, &mut pos).unwrap_or(-1)
                } else {
                    -1
                };
                pos = ret_pos;
                saved_pos = None;
                (mid, line_v)
            } else {
                let Some(line_v) = Self::read_sv(fi_enc, &mut pos) else {
                    break;
                };
                let Some(bci_v) = Self::read_sv(fi_enc, &mut pos) else {
                    break;
                };
                successor_idx = if bci_v < 0 {
                    Self::read_sv(fi_enc, &mut pos).unwrap_or(-1)
                } else {
                    -1
                };
                (val, line_v)
            };

            if let Some(sp) = saved_pos {
                pos = sp;
            }

            last_raw_method_id = Some(raw_method_id);
            is_done = line_enc < 0;
            is_first = false;
        }

        let raw_mid = last_raw_method_id?;
        let method_id = raw_mid as i32 + first_method_id;
        if method_id >= 0 {
            let entry_off = (method_id as usize) * stride;
            if entry_off + stride <= method_table.len() {
                let cidx = Self::read_idx(method_table, entry_off, class_idx_size);
                let nidx = Self::read_idx(method_table, entry_off + class_idx_size, name_idx_size);
                return Some((
                    class_names.get(cidx).cloned().unwrap_or_default(),
                    member_names.get(nidx).cloned().unwrap_or_default(),
                ));
            }
        }
        Some((String::new(), String::new()))
    }

    pub fn get_code_start(&self) -> u64 {
        self.code_start
    }

    pub fn get_code_size(&self) -> u64 {
        self.code_size
    }

    pub fn get_object_constants(&self) -> &[Option<usize>] {
        &self.object_constants
    }

    pub fn get_class_names(&self) -> &[String] {
        &self.class_names
    }

    pub fn get_member_names(&self) -> &[String] {
        &self.member_names
    }

    pub fn get_methods(&self) -> &[CompiledMethod] {
        &self.methods
    }
}
