use g2b_svm::{
    GraalVm25X64SerialProfile, HubKind, ImageHeap, LayoutEncoding, SvmBootstrapper,
    SvmLayoutProfile,
};

#[test]
fn compressed_ref_and_hub_header_round_trip() {
    let profile = GraalVm25X64SerialProfile::new();
    let bytes = vec![0u8; 0x300000];
    let heap = ImageHeap::new(
        bytes,
        0x1402d0000,
        0x80000,
        &profile,
        0x1cf890,
        0x1be308,
        0x1bbeb0,
    );

    let obj_off = 0x1a1ec8usize;
    let compressed = heap.encode_compressed_ref(obj_off);
    assert_eq!(compressed, 0x443d9);
    assert_eq!(heap.decode_compressed_ref(compressed), Some(obj_off));

    let byte_arr_hdr = heap.encode_hub_header_base(0x1cf890) | 0x10;
    assert_eq!(byte_arr_hdr, 0x0093e250);
    assert_eq!(heap.decode_hub_from_header(byte_arr_hdr), Some(0x1cf890));
    assert_eq!(heap.decode_compressed_ref(0), None);
    assert_eq!(heap.decode_hub_from_header(0), None);
}

#[test]
fn layout_encoding_decodes_all_hub_kinds() {
    assert_eq!(LayoutEncoding::new(0).decode_kind(), HubKind::Neutral);
    assert_eq!(LayoutEncoding::new(1).decode_kind(), HubKind::Primitive);
    assert_eq!(LayoutEncoding::new(2).decode_kind(), HubKind::Interface);
    assert_eq!(LayoutEncoding::new(3).decode_kind(), HubKind::Abstract);
    assert_eq!(
        LayoutEncoding::new(24).decode_kind(),
        HubKind::PureInstance { instance_size: 24 }
    );

    let prim_int_arr = ((7u32 << 29) | (8u32 << 8) | 2u32) as i32;
    assert_eq!(
        LayoutEncoding::new(prim_int_arr).decode_kind(),
        HubKind::PrimitiveArray {
            base_offset: 8,
            index_shift: 2
        }
    );

    let obj_arr = ((5u32 << 29) | (8u32 << 8) | 2u32) as i32;
    assert_eq!(
        LayoutEncoding::new(obj_arr).decode_kind(),
        HubKind::ObjectArray {
            base_offset: 8,
            index_shift: 2
        }
    );
    assert_eq!(
        GraalVm25X64SerialProfile::new().get_classfile_major_version(),
        69
    );
}

#[test]
fn detects_vtable_base_offset_for_both_0x40_and_0x48_layouts() {
    let profile = GraalVm25X64SerialProfile::new();
    let code_lo = 0x140001000u64;
    let code_hi = 0x142000000u64;

    for expected_base in [0x40usize, 0x48usize] {
        let mut bytes = vec![0u8; 0x2000];
        let hub_offs = [0x100usize, 0x400, 0x700];
        for (i, &hoff) in hub_offs.iter().enumerate() {
            let vlen = 8u32;
            bytes[hoff + 4..hoff + 8].copy_from_slice(&vlen.to_le_bytes());
            bytes[hoff + expected_base - 8..hoff + expected_base]
                .copy_from_slice(&0x400u64.to_le_bytes());
            for slot in 0..(vlen as usize) {
                let va = code_lo + ((i * 16 + slot) as u64) * 0x100;
                let off = hoff + expected_base + slot * 8;
                bytes[off..off + 8].copy_from_slice(&va.to_le_bytes());
            }
        }
        let heap = ImageHeap::new(bytes, 0x14246e000, 0x80000, &profile, 0, 0, 0);
        let detected = SvmBootstrapper::detect_vtable_base(
            &heap,
            &hub_offs,
            4,
            0x40,
            Some((code_lo, code_hi)),
        );
        assert_eq!(detected, expected_base);
    }
}
