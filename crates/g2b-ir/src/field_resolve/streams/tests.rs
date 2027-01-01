use g2b_svm::{GraalVm25X64SerialProfile, LayoutEncoding, ReflectedFieldInfo};

use super::*;

fn hub(offset: usize, name: &str, refs: &[usize]) -> DynamicHubInfo {
    let mut result = DynamicHubInfo::new(
        offset,
        name.into(),
        None,
        None,
        None,
        None,
        None,
        1,
        0,
        LayoutEncoding::new(48),
        0,
        vec![],
        vec![],
        None,
        None,
    );
    result.set_reference_offsets(refs.to_vec(), true);
    result
}

fn image(bytes: Vec<u8>) -> ImageHeap {
    ImageHeap::new(bytes, 0, 0x1000, &GraalVm25X64SerialProfile::new(), 0, 0, 0)
}

fn put(bytes: &mut [u8], offset: usize, word: u32) {
    bytes[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
}

#[test]
fn a_saved_alias_cannot_redirect_the_system_stream() {
    let out = SystemStream::Out;
    let obj = Some((72, out));
    let unique = [None, Some(72)];
    let aliases = [Some(72), Some(72)];
    let declared = [ReflectedFieldInfo::new(
        "out".into(),
        "java.io.PrintStream".into(),
        0x19,
        12,
    )];
    assert_eq!(SystemStream::match_slot(12, obj, &[], &unique), Some(out));
    assert_eq!(SystemStream::match_slot(12, obj, &[], &aliases), None);
    assert_eq!(SystemStream::match_slot(8, obj, &declared, &aliases), None);
    assert_eq!(
        SystemStream::match_slot(12, obj, &declared, &aliases),
        Some(out)
    );
    // Reflection also works when descriptors were not retained in the heap.
    assert_eq!(
        SystemStream::match_slot(12, None, &declared, &[]),
        Some(out)
    );
    assert_eq!(
        SystemStream::match_slot(8, obj, &declared, &[Some(72)]),
        None
    );
}

#[test]
fn finds_descriptor_word_across_layouts_without_treating_references_as_integers() {
    let mut fd = hub(32, "java.io.FileDescriptor", &[4, 8]);
    fd.set_monitor_offset(16);
    let header = image(vec![]).encode_hub_header_base(fd.get_heap_offset());
    for offset in [12, 20, 36] {
        let mut bytes = vec![0; 256];
        for (obj, number) in [(64, 2), (128, 1), (192, 0)] {
            put(&mut bytes, obj, header);
            for slot in [4, 16, offset] {
                put(&mut bytes, obj + slot, number);
            }
        }
        assert_eq!(descriptor_number_offset(&image(bytes), &fd), Some(offset));
    }
}

#[test]
fn ambiguous_or_missing_layout_requires_explicit_field_metadata() {
    let mut fd = hub(32, "java.io.FileDescriptor", &[4]);
    let header = image(vec![]).encode_hub_header_base(fd.get_heap_offset());
    let mut bytes = vec![0; 256];
    for (obj, number) in [(64, 1), (128, 2)] {
        put(&mut bytes, obj, header);
        put(&mut bytes, obj + 8, number);
        put(&mut bytes, obj + 28, 3 - number);
    }
    let heap = image(bytes);
    assert_eq!(descriptor_number_offset(&heap, &fd), None);
    fd.set_reflected_fields(vec![ReflectedFieldInfo::new(
        "fd".into(),
        "int".into(),
        0,
        28,
    )]);
    assert_eq!(descriptor_number_offset(&heap, &fd), Some(28));
    fd.set_reflected_fields(vec![]);
    fd.set_reference_offsets(vec![], false);
    assert_eq!(descriptor_number_offset(&heap, &fd), None);
}

#[test]
fn follows_only_unambiguous_output_links_and_preserves_standard_stream_identity() {
    let print = hub(16, "java.io.PrintStream", &[8, 12]);
    let output = hub(32, "java.io.BufferedOutputStream", &[20]);
    let fd = hub(48, "java.io.FileDescriptor", &[]);
    let mut skeleton = FieldSkeleton::default();
    skeleton.register_jdk_super_size(
        &output.get_internal_name(),
        Some("java/io/OutputStream".into()),
        48,
    );
    let encoding = image(vec![]);
    let mut bytes = vec![0; 768];
    for (obj, class) in [
        (64, &print),
        (128, &print),
        (192, &print),
        (256, &print),
        (320, &output),
        (384, &output),
        (448, &fd),
        (512, &fd),
        (576, &fd),
        (640, &print),
    ] {
        put(
            &mut bytes,
            obj,
            encoding.encode_hub_header_base(class.get_heap_offset()),
        );
    }
    let link = |obj| encoding.encode_compressed_ref(obj);
    put(&mut bytes, 64 + 8, link(320));
    put(&mut bytes, 320 + 20, link(448));
    put(&mut bytes, 128 + 12, link(512));
    put(&mut bytes, 192 + 8, link(576));
    put(&mut bytes, 256 + 8, link(384));
    put(&mut bytes, 384 + 20, link(384)); // Cycle
    put(&mut bytes, 640 + 8, link(448));
    put(&mut bytes, 640 + 12, link(512)); // Conflicting streams
    put(&mut bytes, 64 + 4, link(512)); // Primitive word resembling a reference
    put(&mut bytes, 448 + 28, 1);
    put(&mut bytes, 512 + 28, 2);
    put(&mut bytes, 576 + 28, 9);
    let heap = image(bytes);
    let offset = descriptor_number_offset(&heap, &fd).unwrap();
    let lookup = |id| {
        [&print, &output, &fd]
            .into_iter()
            .find(|h| h.get_heap_offset() == id)
    };
    let resolve = |obj| system_field(&heap, obj, offset, &skeleton, lookup);
    assert_eq!(resolve(64), Some(SystemStream::Out));
    assert_eq!(resolve(128), Some(SystemStream::Err));
    assert_eq!(resolve(192), None);
    assert_eq!(resolve(256), None);
    assert_eq!(resolve(640), None);
}
