use std::collections::HashSet;

use serde::{Deserialize, Serialize};

use crate::{HubKind, SvmMetadata};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HeapGraphValue {
    Null,
    Int(i32),
    Long(i64),
    Bool(bool),
    Float(f32),
    Double(f64),
    String(String),
    BoxedInt(i32),
    BoxedLong(i64),
    BoxedBool(bool),
    BoxedDouble(f64),
    BoxedFloat(f32),
    ClassRef(String),
    IntArray(Vec<i32>),
    LongArray(Vec<i64>),
    ByteArray(Vec<u8>),
    DoubleArray(Vec<f64>),
    ObjectArray {
        elem_class: String,
        elements: Vec<HeapGraphValue>,
    },
    HashMap {
        entries: Vec<(HeapGraphValue, HeapGraphValue)>,
    },
    ArrayList {
        elements: Vec<HeapGraphValue>,
    },
    HashSet {
        elements: Vec<HeapGraphValue>,
    },
    EnumConstant {
        enum_class: String,
        name: String,
        ordinal: i32,
        prim_words: Vec<(usize, u32)>,
        ref_fields: Vec<(usize, HeapGraphValue)>,
    },
    UserObject {
        class_name: String,
        heap_offset: usize,
        prim_words: Vec<(usize, u32)>,
        ref_fields: Vec<(usize, HeapGraphValue)>,
    },
    OpaqueRef {
        class_name: String,
        heap_offset: usize,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExtractedResource {
    path: String,
    bytes: Vec<u8>,
}

impl ExtractedResource {
    pub fn new(path: String, bytes: Vec<u8>) -> Self {
        Self { path, bytes }
    }

    pub fn get_path(&self) -> &str {
        &self.path
    }

    pub fn get_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

pub struct HeapGraphReader;

impl HeapGraphReader {
    pub fn read_object(meta: &SvmMetadata, heap_offset: usize) -> HeapGraphValue {
        let mut visited = HashSet::new();
        let mut budget = 512usize;
        Self::read_recursive(meta, heap_offset, 0, &mut visited, &mut budget)
    }

    pub fn extract_embedded_resources(meta: &SvmMetadata) -> Vec<ExtractedResource> {
        let heap = meta.get_heap();
        let mut resources = Vec::new();
        let Some(entry_hub) = meta
            .find_hub_by_name("com.oracle.svm.core.jdk.resources.ResourceStorageEntry")
            .or_else(|| meta.find_hub_by_name("com.oracle.svm.core.jdk.ResourceStorageEntry"))
        else {
            return resources;
        };
        let Some(byte_arr_hub) = meta.find_hub_by_name("[B") else {
            return resources;
        };
        let Some(byte_2d_hub) = meta.find_hub_by_name("[[B") else {
            return resources;
        };

        for (idx, inst) in heap
            .find_instances_of_hub(entry_hub.get_heap_offset())
            .into_iter()
            .enumerate()
        {
            for off in (4..=24).step_by(4) {
                if let Ok(Some(arr_off)) = heap.read_ref_field(inst, off)
                    && let Ok(Some(hub_off)) = heap.read_object_hub(arr_off)
                    && hub_off == byte_2d_hub.get_heap_offset()
                    && let Ok(elems) = heap.read_object_array(arr_off)
                    && let Some(Some(first_bytes_off)) = elems.first()
                    && heap.read_object_hub(*first_bytes_off).ok().flatten()
                        == Some(byte_arr_hub.get_heap_offset())
                    && let Ok(raw) = heap.read_byte_array(*first_bytes_off)
                    && !raw.is_empty()
                    && raw.len() <= 1_048_576
                {
                    resources.push(ExtractedResource::new(
                        format!("META-INF/g2b/resources/res_{idx}.bin"),
                        raw.to_vec(),
                    ));
                }
            }
        }
        resources
    }

    fn read_recursive(
        meta: &SvmMetadata,
        heap_offset: usize,
        depth: usize,
        visited: &mut HashSet<usize>,
        budget: &mut usize,
    ) -> HeapGraphValue {
        if *budget == 0 || depth > 4 {
            return HeapGraphValue::OpaqueRef {
                class_name: "java/lang/Object".to_string(),
                heap_offset,
            };
        }
        *budget -= 1;

        let heap = meta.get_heap();
        let Some(hub_off) = heap.read_object_hub(heap_offset).ok().flatten() else {
            return HeapGraphValue::Null;
        };
        let Some(hub) = meta.find_hub_by_offset(hub_off) else {
            return HeapGraphValue::Null;
        };
        let name = hub.get_name();

        let is_leaf = matches!(
            name,
            "java.lang.String"
                | "java.lang.Integer"
                | "java.lang.Long"
                | "java.lang.Boolean"
                | "java.lang.Double"
                | "java.lang.Float"
                | "java.lang.Class"
                | "[I"
                | "[B"
                | "[J"
                | "[D"
        );
        if !is_leaf && !visited.insert(heap_offset) {
            return HeapGraphValue::OpaqueRef {
                class_name: hub.get_internal_name(),
                heap_offset,
            };
        }

        match name {
            "java.lang.String" => heap
                .read_java_string(heap_offset)
                .map(HeapGraphValue::String)
                .unwrap_or(HeapGraphValue::Null),
            "java.lang.Integer" => heap
                .read_i32(heap_offset + 4)
                .map(HeapGraphValue::BoxedInt)
                .unwrap_or(HeapGraphValue::BoxedInt(0)),
            "java.lang.Long" => heap
                .read_i64(heap_offset + 8)
                .map(HeapGraphValue::BoxedLong)
                .unwrap_or(HeapGraphValue::BoxedLong(0)),
            "java.lang.Boolean" => heap
                .read_u8(heap_offset + 4)
                .map(|b| HeapGraphValue::BoxedBool(b != 0))
                .unwrap_or(HeapGraphValue::BoxedBool(false)),
            "java.lang.Double" => heap
                .read_u64(heap_offset + 8)
                .map(|bits| HeapGraphValue::BoxedDouble(f64::from_bits(bits)))
                .unwrap_or(HeapGraphValue::BoxedDouble(0.0)),
            "java.lang.Float" => heap
                .read_u32(heap_offset + 4)
                .map(|bits| HeapGraphValue::BoxedFloat(f32::from_bits(bits)))
                .unwrap_or(HeapGraphValue::BoxedFloat(0.0)),
            "java.lang.Class" => meta
                .find_hub_by_offset(heap_offset)
                .map(|h| HeapGraphValue::ClassRef(h.get_internal_name()))
                .unwrap_or(HeapGraphValue::Null),
            "[I" => heap
                .read_int_array(heap_offset)
                .map(HeapGraphValue::IntArray)
                .unwrap_or_else(|_| HeapGraphValue::IntArray(Vec::new())),
            "[B" => heap
                .read_byte_array(heap_offset)
                .map(|b| HeapGraphValue::ByteArray(b.to_vec()))
                .unwrap_or_else(|_| HeapGraphValue::ByteArray(Vec::new())),
            "[J" => {
                let len = heap.read_u32(heap_offset + 4).unwrap_or(0) as usize;
                let mut out = Vec::with_capacity(len.min(65536));
                for i in 0..len.min(65536) {
                    if let Ok(v) = heap.read_i64(heap_offset + 8 + i * 8) {
                        out.push(v);
                    }
                }
                HeapGraphValue::LongArray(out)
            }
            "[D" => {
                let len = heap.read_u32(heap_offset + 4).unwrap_or(0) as usize;
                let mut out = Vec::with_capacity(len.min(65536));
                for i in 0..len.min(65536) {
                    if let Ok(bits) = heap.read_u64(heap_offset + 8 + i * 8) {
                        out.push(f64::from_bits(bits));
                    }
                }
                HeapGraphValue::DoubleArray(out)
            }
            "java.util.HashMap" => Self::read_hash_map(meta, heap_offset, depth, visited, budget),
            "java.util.ArrayList" => {
                Self::read_array_list(meta, heap_offset, depth, visited, budget)
            }
            "java.util.HashSet" => Self::read_hash_set(meta, heap_offset, depth, visited, budget),
            s if s.starts_with("[L") => {
                let elem_class = s
                    .strip_prefix("[L")
                    .unwrap_or(s)
                    .strip_suffix(';')
                    .unwrap_or(s)
                    .replace('.', "/");
                let refs = heap.read_object_array(heap_offset).unwrap_or_default();
                let limit = refs.len().min(512);
                let mut elements = Vec::with_capacity(limit);
                for r in refs.into_iter().take(limit) {
                    match r {
                        Some(child_off) => elements.push(Self::read_recursive(
                            meta,
                            child_off,
                            depth + 1,
                            visited,
                            budget,
                        )),
                        None => elements.push(HeapGraphValue::Null),
                    }
                }
                HeapGraphValue::ObjectArray {
                    elem_class,
                    elements,
                }
            }
            _ => {
                if hub.get_super_name() == Some("java.lang.Enum") {
                    let enum_name = heap
                        .read_ref_field(heap_offset, 4)
                        .ok()
                        .flatten()
                        .and_then(|s| heap.read_java_string(s))
                        .unwrap_or_else(|| "UNKNOWN".to_string());
                    let ordinal = heap.read_i32(heap_offset + 8).unwrap_or(0);
                    let mut prim_words = Vec::new();
                    let mut ref_fields = Vec::new();
                    if let HubKind::PureInstance { instance_size } =
                        hub.get_layout_encoding().decode_kind()
                    {
                        let size = (instance_size as usize).min(256);
                        let has_refmap = hub.has_decoded_reference_map();
                        let mon = hub.get_monitor_offset() as usize;
                        for off in (4..size).step_by(4) {
                            if mon != 0 && off == mon {
                                continue;
                            }
                            let raw = heap.read_u32(heap_offset + off).unwrap_or(0);
                            if has_refmap {
                                if hub.is_reference_offset(off) {
                                    if let Some(child_off) = heap.decode_compressed_ref(raw) {
                                        let child_val = Self::read_recursive(
                                            meta,
                                            child_off,
                                            depth + 1,
                                            visited,
                                            budget,
                                        );
                                        ref_fields.push((off, child_val));
                                    }
                                    continue;
                                }
                            } else if let Some(child_off) = heap.decode_compressed_ref(raw)
                                && let Ok(Some(child_hub)) = heap.read_object_hub(child_off)
                                && meta.find_hub_by_offset(child_hub).is_some()
                            {
                                let child_val = Self::read_recursive(
                                    meta,
                                    child_off,
                                    depth + 1,
                                    visited,
                                    budget,
                                );
                                ref_fields.push((off, child_val));
                                continue;
                            }
                            if raw != 0 {
                                prim_words.push((off, raw));
                            }
                        }
                    }
                    HeapGraphValue::EnumConstant {
                        enum_class: hub.get_internal_name(),
                        name: enum_name,
                        ordinal,
                        prim_words,
                        ref_fields,
                    }
                } else if let HubKind::PureInstance { instance_size } =
                    hub.get_layout_encoding().decode_kind()
                {
                    let size = (instance_size as usize).min(256);
                    let has_refmap = hub.has_decoded_reference_map();
                    let mon = hub.get_monitor_offset() as usize;
                    let mut prim_words = Vec::new();
                    let mut ref_fields = Vec::new();
                    for off in (4..size).step_by(4) {
                        if mon != 0 && off == mon {
                            continue;
                        }
                        let raw = heap.read_u32(heap_offset + off).unwrap_or(0);
                        if has_refmap {
                            if hub.is_reference_offset(off) {
                                if let Some(child_off) = heap.decode_compressed_ref(raw) {
                                    let child_val = Self::read_recursive(
                                        meta,
                                        child_off,
                                        depth + 1,
                                        visited,
                                        budget,
                                    );
                                    ref_fields.push((off, child_val));
                                }
                                continue;
                            }
                        } else if let Some(child_off) = heap.decode_compressed_ref(raw)
                            && let Ok(Some(child_hub)) = heap.read_object_hub(child_off)
                            && meta.find_hub_by_offset(child_hub).is_some()
                        {
                            let child_val =
                                Self::read_recursive(meta, child_off, depth + 1, visited, budget);
                            ref_fields.push((off, child_val));
                            continue;
                        }
                        if raw != 0 {
                            prim_words.push((off, raw));
                        }
                    }
                    HeapGraphValue::UserObject {
                        class_name: hub.get_internal_name(),
                        heap_offset,
                        prim_words,
                        ref_fields,
                    }
                } else {
                    HeapGraphValue::OpaqueRef {
                        class_name: hub.get_internal_name(),
                        heap_offset,
                    }
                }
            }
        }
    }

    fn read_hash_map(
        meta: &SvmMetadata,
        map_off: usize,
        depth: usize,
        visited: &mut HashSet<usize>,
        budget: &mut usize,
    ) -> HeapGraphValue {
        let heap = meta.get_heap();
        let mut entries = Vec::new();
        let mut table_off = None;
        for field_off in (4..=40).step_by(4) {
            if let Ok(Some(r)) = heap.read_ref_field(map_off, field_off)
                && let Ok(Some(h)) = heap.read_object_hub(r)
                && let Some(hub) = meta.find_hub_by_offset(h)
                && hub.get_name() == "[Ljava.util.HashMap$Node;"
            {
                table_off = Some(r);
                break;
            }
        }
        if let Some(toff) = table_off
            && let Ok(buckets) = heap.read_object_array(toff)
        {
            'outer: for bucket in buckets.into_iter().flatten() {
                let mut node_opt = Some(bucket);
                let mut guard = 0usize;
                while let Some(node_off) = node_opt {
                    guard += 1;
                    if guard > 256 || entries.len() >= 256 || *budget == 0 {
                        break 'outer;
                    }
                    let key = heap
                        .read_ref_field(node_off, 4)
                        .ok()
                        .flatten()
                        .map(|k| Self::read_recursive(meta, k, depth + 1, visited, budget))
                        .unwrap_or(HeapGraphValue::Null);
                    let val = heap
                        .read_ref_field(node_off, 8)
                        .ok()
                        .flatten()
                        .map(|v| Self::read_recursive(meta, v, depth + 1, visited, budget))
                        .unwrap_or(HeapGraphValue::Null);
                    entries.push((key, val));
                    node_opt = heap.read_ref_field(node_off, 12).ok().flatten();
                }
            }
        }
        HeapGraphValue::HashMap { entries }
    }

    fn read_array_list(
        meta: &SvmMetadata,
        list_off: usize,
        depth: usize,
        visited: &mut HashSet<usize>,
        budget: &mut usize,
    ) -> HeapGraphValue {
        let heap = meta.get_heap();
        let size = heap.read_i32(list_off + 12).unwrap_or(0).max(0) as usize;
        let mut elements = Vec::new();
        if let Ok(Some(data_off)) = heap.read_ref_field(list_off, 8)
            && let Ok(refs) = heap.read_object_array(data_off)
        {
            for r in refs.into_iter().take(size.min(512)) {
                if *budget == 0 {
                    break;
                }
                match r {
                    Some(child) => elements.push(Self::read_recursive(
                        meta,
                        child,
                        depth + 1,
                        visited,
                        budget,
                    )),
                    None => elements.push(HeapGraphValue::Null),
                }
            }
        }
        HeapGraphValue::ArrayList { elements }
    }

    fn read_hash_set(
        meta: &SvmMetadata,
        set_off: usize,
        depth: usize,
        visited: &mut HashSet<usize>,
        budget: &mut usize,
    ) -> HeapGraphValue {
        let heap = meta.get_heap();
        let mut elements = Vec::new();
        if let Ok(Some(map_off)) = heap.read_ref_field(set_off, 4)
            && let HeapGraphValue::HashMap { entries } =
                Self::read_hash_map(meta, map_off, depth, visited, budget)
        {
            for (k, _) in entries {
                elements.push(k);
            }
        }
        HeapGraphValue::HashSet { elements }
    }
}
