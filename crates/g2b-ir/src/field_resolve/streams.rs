use std::collections::{HashMap, HashSet};

use g2b_svm::{DynamicHubInfo, HubKind, ImageHeap, SvmMetadata};

use super::FieldSkeleton;
use crate::{JavaType, JdkMethodSig, JdkSymbols, JirExpr, SystemStream};

impl SystemStream {
    /// Evaluate the active stream at the original read, before any redirection.
    pub fn load(self) -> JirExpr {
        let java_type = self.java_type();
        JirExpr::LoadStatic {
            owner: "java/lang/System".into(),
            name: self.field_name().into(),
            desc: java_type.get_descriptor(),
            java_type,
        }
    }

    // A saved copy of System.out must keep its original value after setOut.
    // Only a confirmed System field may redirect the process-wide stream.
    pub(crate) fn for_static_slot(
        meta: &SvmMetadata,
        array: usize,
        disp: usize,
        object: Option<(usize, Self)>,
    ) -> Option<Self> {
        let fields = meta.get_static_fields();
        if fields.get_object_array_offset() != Some(array) {
            return None;
        }
        let declared = meta
            .find_hub_by_name("java.lang.System")
            .map_or(&[][..], DynamicHubInfo::get_reflected_fields);
        Self::match_slot(disp, object, declared, fields.get_object_refs())
    }

    fn match_slot(
        disp: usize,
        object: Option<(usize, Self)>,
        declared: &[g2b_svm::ReflectedFieldInfo],
        references: &[Option<usize>],
    ) -> Option<Self> {
        let mut found_elsewhere = false;
        for field in declared {
            if !field.is_static()
                || field.get_offset() <= 0
                || field.get_type_name() != "java.io.PrintStream"
            {
                continue;
            }
            let named = [Self::Out, Self::Err]
                .into_iter()
                .find(|s| s.field_name() == field.get_name());
            if field.get_offset() as usize == disp {
                return named;
            }
            if let Some((_, candidate)) = object {
                found_elsewhere |= named == Some(candidate);
            }
        }
        let (obj, stream) = object?;
        (!found_elsewhere
            && references
                .iter()
                .filter(|&&v| v == Some(obj))
                .take(2)
                .count()
                == 1)
            .then_some(stream)
    }

    /// The JVM exposes final fields, so a native slot write needs the public setter.
    pub fn setter(self, jdk: &JdkSymbols) -> Option<JdkMethodSig> {
        let ty = self.java_type();
        jdk.resolve_public_call(
            "java/lang/System",
            self.setter_name(),
            &[Some(ty.clone())],
            &[],
            Some(1),
            Some(0),
            Some(false),
        )
        .filter(|sig| {
            sig.is_static() && sig.get_params() == [ty] && *sig.get_return_type() == JavaType::Void
        })
    }
}

/// Resolve the image objects once, before lifting methods in parallel. A PrintStream
/// may also wrap a file or a VM logger, so its class alone cannot identify System.out.
pub(super) fn discover(
    meta: &SvmMetadata,
    skeleton: &FieldSkeleton,
) -> HashMap<usize, SystemStream> {
    let mut streams = HashMap::new();
    let heap = meta.get_heap();
    let Some(print) = meta.find_hub_by_name("java.io.PrintStream") else {
        return streams;
    };
    let Some(fd) = meta.find_hub_by_name("java.io.FileDescriptor") else {
        return streams;
    };
    let Some(offset) = descriptor_number_offset(heap, fd) else {
        return streams;
    };
    for obj in heap.find_instances_of_hub(print.get_heap_offset()) {
        if let Some(stream) = system_field(heap, obj, offset, skeleton, |hub| {
            meta.find_hub_by_offset(hub)
        }) {
            streams.insert(obj, stream);
        }
    }
    streams
}

fn descriptor_number_offset(heap: &ImageHeap, fd: &DynamicHubInfo) -> Option<usize> {
    let HubKind::PureInstance { instance_size } = fd.get_layout_encoding().decode_kind() else {
        return None;
    };
    let size = instance_size as usize;
    let is_primitive = |offset: usize| {
        offset >= 4
            && offset + 4 <= size
            && offset.is_multiple_of(4)
            && !fd.is_reference_offset(offset)
            && offset != usize::from(fd.get_monitor_offset())
    };
    for field in fd.get_reflected_fields() {
        if !field.is_static()
            && field.get_name() == "fd"
            && matches!(field.get_type_name(), "int" | "I")
            && let Ok(offset) = usize::try_from(field.get_offset())
            && is_primitive(offset)
        {
            return Some(offset);
        }
    }

    // Reflection metadata is optional. Only accept a unique non-reference word
    // that distinguishes stdout and stderr across instances of the same layout.
    if !fd.has_decoded_reference_map() {
        return None;
    }
    let descriptors = heap.find_instances_of_hub(fd.get_heap_offset());
    if descriptors.len() < 2 || size > heap.get_bytes().len() {
        return None;
    }
    let mut candidates = (4..size).step_by(4).filter(|&offset| {
        if !is_primitive(offset) {
            return false;
        }
        let mut stdout = false;
        let mut stderr = false;
        for &obj in &descriptors {
            match heap.read_i32(obj + offset) {
                Ok(1) => stdout = true,
                Ok(2) => stderr = true,
                _ => {}
            }
        }
        stdout && stderr
    });
    let offset = candidates.next()?;
    candidates.next().is_none().then_some(offset)
}

/// Follow the unique chain of output streams using the GC reference maps.
/// Writers, locks, primitive words and adjacent objects are not stream links.
fn system_field<'a>(
    heap: &ImageHeap,
    mut obj: usize,
    fd_offset: usize,
    skeleton: &FieldSkeleton,
    hub_at: impl Fn(usize) -> Option<&'a DynamicHubInfo>,
) -> Option<SystemStream> {
    let mut visited = HashSet::new();
    while visited.insert(obj) {
        let hub = hub_at(heap.read_object_hub(obj).ok()??)?;
        if hub.get_name() == "java.io.FileDescriptor" {
            return match heap.read_i32(obj + fd_offset).ok()? {
                1 => Some(SystemStream::Out),
                2 => Some(SystemStream::Err),
                _ => None,
            };
        }
        let HubKind::PureInstance { instance_size } = hub.get_layout_encoding().decode_kind()
        else {
            return None;
        };
        let mut links = hub.get_reference_offsets().iter().filter_map(|&offset| {
            if offset + 4 > instance_size as usize {
                return None;
            }
            let child = heap.read_ref_field(obj, offset).ok()??;
            let target = hub_at(heap.read_object_hub(child).ok()??)?;
            match target.get_name() {
                "java.io.FileDescriptor" => Some(child),
                // A wrapper around another PrintStream is a distinct stream.
                "java.io.PrintStream" => None,
                _ => skeleton
                    .is_subtype_name(&target.get_internal_name(), "java/io/OutputStream")
                    .then_some(child),
            }
        });
        let next = links.next()?;
        if links.any(|other| other != next) {
            return None;
        }
        obj = next;
    }
    None
}

#[cfg(test)]
mod tests;
