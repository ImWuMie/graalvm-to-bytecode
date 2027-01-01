use std::collections::{HashMap, HashSet};

use g2b_binary::BinaryImage;

use crate::field_meta::{FieldMetaDecoder, HeapFieldObservation};
use crate::{
    CodeInfoData, DynamicHubInfo, GraalVm25X64SerialProfile, ImageHeap, LayoutEncoding,
    StaticFieldsRegion, SvmError, SvmLayoutProfile, SvmResult,
};

#[derive(Clone)]
pub struct SvmMetadata {
    profile_name: String,
    jdk_major_version: u16,
    classfile_major_version: u16,
    heap: std::sync::Arc<ImageHeap>,
    hubs: Vec<DynamicHubInfo>,
    hub_by_offset: HashMap<usize, usize>,
    hub_by_name: HashMap<String, usize>,
    code_info: CodeInfoData,
    static_fields: StaticFieldsRegion,
    main_class: Option<String>,
    vtable_base_offset: usize,
}

impl SvmMetadata {
    /// Return a private view of the metadata with relocated class names.
    /// The heap, hub offsets and code addresses keep their original identity.
    pub fn relocated(&self, names: &HashMap<String, String>) -> Self {
        let mut view = self.clone();
        let rename = |name: &mut String| {
            if let Some(new) = names.get(name) {
                name.clone_from(new);
            } else if name.starts_with('[')
                && let Some((rank, component)) = name.split_once('L')
                && let Some(new) = component.strip_suffix(';').and_then(|s| names.get(s))
            {
                *name = format!("{rank}L{new};");
            }
        };
        for hub in &mut view.hubs {
            hub.rename_classes(&rename);
        }
        view.hub_by_name = view
            .hubs
            .iter()
            .enumerate()
            .map(|(i, hub)| (hub.get_name().to_owned(), i))
            .collect();
        view.code_info.rename_classes(&rename);
        if let Some(main) = &mut view.main_class {
            rename(main);
        }
        view
    }

    pub fn find_hub_by_offset(&self, offset: usize) -> Option<&DynamicHubInfo> {
        self.hub_by_offset.get(&offset).map(|&idx| &self.hubs[idx])
    }

    pub fn find_hub_by_compressed_ref(&self, compressed: u32) -> Option<&DynamicHubInfo> {
        let off = self.heap.decode_compressed_ref(compressed)?;
        self.find_hub_by_offset(off)
    }

    pub fn find_hub_by_name(&self, name: &str) -> Option<&DynamicHubInfo> {
        self.hub_by_name.get(name).map(|&idx| &self.hubs[idx])
    }

    pub fn sample_heap_instance_fields(
        &self,
        target_hub_offsets: &HashSet<usize>,
    ) -> HashMap<(usize, usize), HeapFieldObservation> {
        FieldMetaDecoder::sample_heap_instance_fields(
            &self.heap,
            &self.hubs,
            &self.hub_by_offset,
            target_hub_offsets,
        )
    }

    pub fn get_profile_name(&self) -> &str {
        &self.profile_name
    }

    pub fn get_jdk_major_version(&self) -> u16 {
        self.jdk_major_version
    }

    pub fn get_classfile_major_version(&self) -> u16 {
        self.classfile_major_version
    }

    pub fn get_heap(&self) -> &ImageHeap {
        &self.heap
    }

    pub fn get_hubs(&self) -> &[DynamicHubInfo] {
        &self.hubs
    }

    pub fn get_code_info(&self) -> &CodeInfoData {
        &self.code_info
    }

    pub fn get_static_fields(&self) -> &StaticFieldsRegion {
        &self.static_fields
    }

    pub fn get_main_class(&self) -> Option<&str> {
        self.main_class.as_deref()
    }

    pub fn get_vtable_base_offset(&self) -> usize {
        self.vtable_base_offset
    }
}

pub struct SvmBootstrapper {
    profile: Box<dyn SvmLayoutProfile>,
}

impl SvmBootstrapper {
    pub fn new(profile: Box<dyn SvmLayoutProfile>) -> Self {
        Self { profile }
    }

    pub fn with_default_profile() -> Self {
        Self::new(Box::new(GraalVm25X64SerialProfile::new()))
    }

    pub fn bootstrap(&self, image: &dyn BinaryImage) -> SvmResult<SvmMetadata> {
        let (section_va, heap_bytes) = self.locate_heap_section(image)?;
        let (start_offset, byte_array_hub, string_hub, class_hub) =
            self.discover_core_hubs(heap_bytes)?;

        let heap = ImageHeap::new(
            heap_bytes.to_vec(),
            section_va,
            start_offset,
            self.profile.as_ref(),
            byte_array_hub,
            string_hub,
            class_hub,
        );

        let code_va_range = self.resolve_code_va_range(image);
        let (mut hubs, vtable_base_offset) = self.scan_all_hubs(&heap, code_va_range)?;
        let mut hub_by_offset = HashMap::with_capacity(hubs.len());
        let mut hub_by_name = HashMap::with_capacity(hubs.len());
        let mut hub_names = HashMap::with_capacity(hubs.len());
        for (idx, hub) in hubs.iter().enumerate() {
            hub_by_offset.insert(hub.get_heap_offset(), idx);
            hub_by_name.insert(hub.get_name().to_string(), idx);
            hub_names.insert(hub.get_heap_offset(), hub.get_name().to_string());
        }

        FieldMetaDecoder::decode_reference_maps(
            &heap,
            &mut hubs,
            &hub_by_name,
            self.profile.as_ref(),
        );
        FieldMetaDecoder::decode_enum_constants(&heap, &mut hubs);

        let ici_hub = hub_by_name
            .get("com.oracle.svm.core.code.ImageCodeInfo")
            .map(|&i| hubs[i].get_heap_offset())
            .ok_or_else(|| SvmError::Bootstrap("ImageCodeInfo hub not found".into()))?;
        let ici_instances = heap.find_instances_of_hub(ici_hub);
        let ici_offset = ici_instances
            .into_iter()
            .next()
            .ok_or_else(|| SvmError::Bootstrap("ImageCodeInfo singleton not found".into()))?;

        let code_info = CodeInfoData::decode(
            &heap,
            ici_offset,
            self.profile.as_ref(),
            &hub_names,
            image.get_function_bounds(),
        )?;

        FieldMetaDecoder::decode_reflection_fields(
            &heap,
            &mut hubs,
            &hub_by_name,
            &code_info,
            self.profile.as_ref(),
        );

        let static_base_hub = hub_by_name
            .get("com.oracle.svm.core.MultiLayeredStaticFieldsBase")
            .map(|&i| hubs[i].get_heap_offset());
        let obj_arr_hub = hub_by_name
            .get("[Ljava.lang.Object;")
            .map(|&i| hubs[i].get_heap_offset());
        let mut static_fields =
            StaticFieldsRegion::discover(&heap, static_base_hub, byte_array_hub, obj_arr_hub)?;
        static_fields.recover_object_array(&heap, &hubs, &hub_by_name);

        let main_class = self.detect_main_class(&hubs, &hub_by_name, &code_info);

        Ok(SvmMetadata {
            profile_name: self.profile.get_profile_name().to_string(),
            jdk_major_version: self.profile.get_jdk_major_version(),
            classfile_major_version: self.profile.get_classfile_major_version(),
            heap: std::sync::Arc::new(heap),
            hubs,
            hub_by_offset,
            hub_by_name,
            code_info,
            static_fields,
            main_class,
            vtable_base_offset,
        })
    }

    pub fn detect_vtable_base(
        heap: &ImageHeap,
        hub_offsets: &[usize],
        vtable_len_off: usize,
        default_base: usize,
        code_va_range: Option<(u64, u64)>,
    ) -> usize {
        let Some((lo, hi)) = code_va_range else {
            return default_base;
        };
        let in_code = |v: u64| v >= lo && v < hi;
        let candidates = [0x38usize, 0x40, 0x48, 0x50, 0x58];
        let mut best_base = default_base;
        let mut best_votes = 0usize;

        for cand in candidates {
            let mut votes = 0usize;
            for &off in hub_offsets {
                let vlen = heap.read_u32(off + vtable_len_off).unwrap_or(0) as usize;
                if !(4..=4096).contains(&vlen) {
                    continue;
                }
                let prev_in = cand >= 8 && heap.read_u64(off + cand - 8).ok().is_some_and(in_code);
                let first_in = heap.read_u64(off + cand).ok().is_some_and(in_code);
                let second_in = heap.read_u64(off + cand + 8).ok().is_some_and(in_code);
                let last_in = heap
                    .read_u64(off + cand + (vlen - 1) * 8)
                    .ok()
                    .is_some_and(in_code);
                if !prev_in && first_in && second_in && last_in {
                    votes += 1;
                }
            }
            if votes > best_votes || (votes == best_votes && votes > 0 && cand == default_base) {
                best_votes = votes;
                best_base = cand;
            }
        }
        best_base
    }

    fn resolve_code_va_range(&self, image: &dyn BinaryImage) -> Option<(u64, u64)> {
        if let Some(sec) = image.get_section_by_name(".text") {
            let start = sec.get_virtual_address();
            let end = start.saturating_add(sec.get_virtual_size());
            if end > start {
                return Some((start, end));
            }
        }
        let bounds = image.get_function_bounds();
        if bounds.is_empty() {
            return None;
        }
        let lo = bounds.iter().map(|b| b.get_start_va()).min()?;
        let hi = bounds.iter().map(|b| b.get_end_va()).max()?;
        (hi > lo).then_some((lo, hi))
    }

    fn locate_heap_section<'a>(&self, image: &'a dyn BinaryImage) -> SvmResult<(u64, &'a [u8])> {
        for candidate in self.profile.get_heap_section_candidates() {
            if let Some(sec) = image.get_section_by_name(candidate) {
                let bytes = image.get_section_bytes(candidate)?;
                return Ok((sec.get_virtual_address(), bytes));
            }
        }
        Err(SvmError::Bootstrap(
            "SubstrateVM image heap section (.svm_hea/.svm_heap) not found".into(),
        ))
    }

    fn discover_core_hubs(&self, heap: &[u8]) -> SvmResult<(usize, usize, usize, usize)> {
        let anchors = ["java.lang.Class", "java.lang.String", "java.lang.Object"];
        let shift = self.profile.get_alignment_shift();
        let reserved = self.profile.get_hub_reserved_bits();
        let str_off = self.profile.get_string_offsets();
        let arr_len_off = self.profile.get_array_length_offset();
        let arr_base_off = self.profile.get_array_base_offset();

        for anchor in anchors {
            let needle = anchor.as_bytes();
            let java_hash = Self::java_string_hash(anchor);
            let hash_bytes = java_hash.to_le_bytes();

            let mut byte_arr_candidates = Vec::new();
            let mut pos = 0usize;
            while let Some(rel) = Self::find_subslice(&heap[pos..], needle) {
                let abs = pos + rel;
                if abs >= arr_base_off && (abs - arr_base_off).is_multiple_of(8) {
                    let obj_off = abs - arr_base_off;
                    let len = u32::from_le_bytes([
                        heap[obj_off + arr_len_off],
                        heap[obj_off + arr_len_off + 1],
                        heap[obj_off + arr_len_off + 2],
                        heap[obj_off + arr_len_off + 3],
                    ]) as usize;
                    if len == needle.len() {
                        let arr_hdr = u32::from_le_bytes([
                            heap[obj_off],
                            heap[obj_off + 1],
                            heap[obj_off + 2],
                            heap[obj_off + 3],
                        ]);
                        byte_arr_candidates.push((obj_off, arr_hdr));
                    }
                }
                pos = abs + 1;
            }

            let mut hpos = 0usize;
            while let Some(rel) = Self::find_subslice(&heap[hpos..], &hash_bytes) {
                let abs = hpos + rel;
                if abs >= str_off.hash && (abs - str_off.hash).is_multiple_of(8) {
                    let str_obj = abs - str_off.hash;
                    if str_obj + 16 <= heap.len() && heap[str_obj + str_off.coder] == 0 {
                        let str_hdr = u32::from_le_bytes([
                            heap[str_obj],
                            heap[str_obj + 1],
                            heap[str_obj + 2],
                            heap[str_obj + 3],
                        ]);
                        let val_ref = u32::from_le_bytes([
                            heap[str_obj + str_off.value],
                            heap[str_obj + str_off.value + 1],
                            heap[str_obj + str_off.value + 2],
                            heap[str_obj + str_off.value + 3],
                        ]);
                        if val_ref == 0 || str_hdr == 0 {
                            hpos = abs + 1;
                            continue;
                        }
                        let decoded_va_like = (val_ref as usize) << shift;
                        for &(arr_off, arr_hdr) in &byte_arr_candidates {
                            if decoded_va_like < arr_off {
                                continue;
                            }
                            let start_offset = decoded_va_like - arr_off;
                            if !start_offset.is_multiple_of(0x1000) || start_offset > 0x10_00000 {
                                continue;
                            }
                            let decode_hub = |hdr: u32| -> Option<usize> {
                                (((hdr >> reserved) as usize) << shift).checked_sub(start_offset)
                            };
                            let Some(byte_arr_hub) = decode_hub(arr_hdr) else {
                                continue;
                            };
                            let Some(string_hub) = decode_hub(str_hdr) else {
                                continue;
                            };
                            if string_hub + 8 > heap.len() || byte_arr_hub + 8 > heap.len() {
                                continue;
                            }
                            let str_hub_hdr = u32::from_le_bytes([
                                heap[string_hub],
                                heap[string_hub + 1],
                                heap[string_hub + 2],
                                heap[string_hub + 3],
                            ]);
                            let Some(class_hub) = decode_hub(str_hub_hdr) else {
                                continue;
                            };
                            if class_hub + 8 > heap.len() {
                                continue;
                            }
                            let class_self_hdr = u32::from_le_bytes([
                                heap[class_hub],
                                heap[class_hub + 1],
                                heap[class_hub + 2],
                                heap[class_hub + 3],
                            ]);
                            if decode_hub(class_self_hdr) == Some(class_hub) {
                                return Ok((start_offset, byte_arr_hub, string_hub, class_hub));
                            }
                        }
                    }
                }
                hpos = abs + 1;
            }
        }

        Err(SvmError::Bootstrap(
            "failed to verify self-referential DynamicHub fixed point in image heap".into(),
        ))
    }

    fn scan_all_hubs(
        &self,
        heap: &ImageHeap,
        code_va_range: Option<(u64, u64)>,
    ) -> SvmResult<(Vec<DynamicHubInfo>, usize)> {
        let hub_off = self.profile.get_hub_offsets();
        let comp_off = self.profile.get_companion_offsets();
        let class_hub = heap.get_class_hub();

        let raw_hub_offsets = heap.find_instances_of_hub(class_hub);
        let resolved_vtable_base = Self::detect_vtable_base(
            heap,
            &raw_hub_offsets,
            hub_off.vtable_length,
            hub_off.vtable_base,
            code_va_range,
        );
        let mut raw_names: HashMap<usize, String> = HashMap::with_capacity(raw_hub_offsets.len());
        let mut hub_off_by_name: HashMap<&str, usize> = HashMap::new();
        for &off in &raw_hub_offsets {
            if let Ok(Some(name_ref)) = heap.read_ref_field(off, hub_off.name)
                && let Some(name) = heap.read_java_string(name_ref)
            {
                raw_names.insert(off, name);
            }
        }
        for (&off, name) in &raw_names {
            if matches!(
                name.as_str(),
                "java.lang.String" | "java.lang.Object" | "java.util.List"
            ) {
                hub_off_by_name.insert(name.as_str(), off);
            }
        }

        let str_comp = hub_off_by_name
            .get("java.lang.String")
            .and_then(|&o| heap.read_ref_field(o, hub_off.companion).ok().flatten());
        let obj_comp = hub_off_by_name
            .get("java.lang.Object")
            .and_then(|&o| heap.read_ref_field(o, hub_off.companion).ok().flatten());
        let list_comp = hub_off_by_name
            .get("java.util.List")
            .and_then(|&o| heap.read_ref_field(o, hub_off.companion).ok().flatten());

        let mut resolved_modifiers_off = comp_off.modifiers;
        let mut mod_candidates = vec![comp_off.modifiers];
        for cand in [0x48usize, 0x4c, 0x50, 0x54, 0x58, 0x5c, 0x60, 0x64] {
            if !mod_candidates.contains(&cand) {
                mod_candidates.push(cand);
            }
        }
        for cand in mod_candidates {
            let str_ok = str_comp
                .and_then(|c| heap.read_u32(c + cand).ok())
                .is_some_and(|v| v == 0x0011);
            let obj_ok = obj_comp
                .and_then(|c| heap.read_u32(c + cand).ok())
                .is_some_and(|v| v == 0x0001);
            let list_ok = list_comp
                .map(|c| heap.read_u32(c + cand).ok() == Some(0x0601))
                .unwrap_or(true);
            if str_ok && obj_ok && list_ok {
                resolved_modifiers_off = cand;
                break;
            }
        }

        let mut hubs = Vec::with_capacity(raw_names.len());
        for &off in &raw_hub_offsets {
            let Some(name) = raw_names.get(&off).cloned() else {
                continue;
            };
            let vtable_len = heap.read_u32(off + hub_off.vtable_length).unwrap_or(0) as usize;
            let component_hub_offset = heap
                .read_ref_field(off, hub_off.component_type)
                .ok()
                .flatten();
            let companion_offset = heap.read_ref_field(off, hub_off.companion).ok().flatten();
            let layout_encoding =
                LayoutEncoding::new(heap.read_i32(off + hub_off.layout_encoding).unwrap_or(0));
            let reference_map_index = heap
                .read_i32(off + hub_off.reference_map_index)
                .unwrap_or(-1);
            let flags = heap.read_u16(off + hub_off.flags).unwrap_or(0);

            let mut vtable = Vec::with_capacity(vtable_len.min(4096));
            if vtable_len <= 4096 {
                for slot in 0..vtable_len {
                    if let Ok(addr) = heap.read_u64(off + resolved_vtable_base + slot * 8) {
                        vtable.push(addr);
                    }
                }
            }

            let mut super_hub_offset = None;
            let mut super_name = None;
            let mut source_file_name = None;
            let mut class_loader_name = None;
            let mut modifiers = 0u32;
            let mut interfaces = Vec::new();
            let mut enum_constants_offset = None;

            if let Some(comp) = companion_offset {
                super_hub_offset = heap.read_ref_field(comp, comp_off.super_hub).ok().flatten();
                super_name = super_hub_offset.and_then(|sh| raw_names.get(&sh).cloned());
                source_file_name = heap
                    .read_ref_field(comp, comp_off.source_file_name)
                    .ok()
                    .flatten()
                    .and_then(|s| heap.read_java_string(s));
                modifiers = heap.read_u32(comp + resolved_modifiers_off).unwrap_or(0);
                enum_constants_offset = heap
                    .read_ref_field(comp, comp_off.enum_constants_ref)
                    .ok()
                    .flatten();

                if let Ok(Some(loader_obj)) = heap.read_ref_field(comp, comp_off.class_loader)
                    && let Ok(Some(loader_hub)) = heap.read_object_hub(loader_obj)
                {
                    class_loader_name = raw_names.get(&loader_hub).cloned();
                }

                if let Ok(Some(if_enc)) = heap.read_ref_field(comp, comp_off.interfaces_encoding)
                    && let Ok(Some(if_hub)) = heap.read_object_hub(if_enc)
                {
                    if if_hub == class_hub {
                        if let Some(inm) = raw_names.get(&if_enc) {
                            interfaces.push(inm.clone());
                        }
                    } else if let Ok(arr) = heap.read_object_array(if_enc) {
                        for elem in arr.into_iter().flatten() {
                            if let Some(inm) = raw_names.get(&elem) {
                                interfaces.push(inm.clone());
                            }
                        }
                    }
                }
            }

            hubs.push(DynamicHubInfo::new(
                off,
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
                interfaces,
                vtable,
                companion_offset,
                enum_constants_offset,
            ));
        }

        Ok((hubs, resolved_vtable_base))
    }

    fn detect_main_class(
        &self,
        hubs: &[DynamicHubInfo],
        hub_by_name: &HashMap<String, usize>,
        code_info: &CodeInfoData,
    ) -> Option<String> {
        for method in code_info.get_methods() {
            if method.get_method_name() == "main" {
                let cls = method.get_class_name();
                if let Some(&idx) = hub_by_name.get(cls)
                    && hubs[idx].is_app_class_loader()
                {
                    return Some(cls.to_string());
                }
            }
        }
        for method in code_info.get_methods() {
            if method.get_method_name() == "main"
                && !method.get_class_name().starts_with("com.oracle.svm.")
                && !method.get_class_name().starts_with("java.")
                && !method.get_class_name().starts_with("jdk.")
            {
                return Some(method.get_class_name().to_string());
            }
        }
        None
    }

    fn java_string_hash(s: &str) -> u32 {
        let mut h: u32 = 0;
        for b in s.bytes() {
            h = h.wrapping_mul(31).wrapping_add(b as u32);
        }
        h
    }

    fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
        if needle.is_empty() || needle.len() > haystack.len() {
            return None;
        }
        let first = needle[0];
        let mut i = 0usize;
        let limit = haystack.len() - needle.len();
        while i <= limit {
            if haystack[i] == first && &haystack[i..i + needle.len()] == needle {
                return Some(i);
            }
            i += 1;
        }
        None
    }
}
