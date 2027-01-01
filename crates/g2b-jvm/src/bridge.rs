use crate::{ConstantPool, EmittedClass};

pub const BRIDGE_CLASS_NAME: &str = "__g2b_rt/SvmJdkBridge";

pub struct SvmJdkBridgeEmitter;

impl SvmJdkBridgeEmitter {
    pub fn emit(major_version: u16) -> EmittedClass {
        let mut cp = ConstantPool::new();
        let this_cls = cp.add_class(BRIDGE_CLASS_NAME);
        let super_cls = cp.add_class("java/lang/Object");
        let code_attr = cp.add_utf8("Code");
        let smt_attr = cp.add_utf8("StackMapTable");

        let str_len_ref = cp.add_methodref("java/lang/String", "length", "()I");
        let str_char_at_ref = cp.add_methodref("java/lang/String", "charAt", "(I)C");
        let str_valof_ref = cp.add_methodref(
            "java/lang/String",
            "valueOf",
            "(Ljava/lang/Object;)Ljava/lang/String;",
        );
        let str_concat_ref = cp.add_methodref(
            "java/lang/String",
            "concat",
            "(Ljava/lang/String;)Ljava/lang/String;",
        );
        let str_getbytes_ref = cp.add_methodref(
            "java/lang/String",
            "getBytes",
            "(Ljava/nio/charset/Charset;)[B",
        );
        let str_init_cs_ref = cp.add_methodref(
            "java/lang/String",
            "<init>",
            "([BLjava/nio/charset/Charset;)V",
        );
        let str_replace_ref =
            cp.add_methodref("java/lang/String", "replace", "(CC)Ljava/lang/String;");
        let iso_fref = cp.add_fieldref(
            "java/nio/charset/StandardCharsets",
            "ISO_8859_1",
            "Ljava/nio/charset/Charset;",
        );
        let utf16_fref = cp.add_fieldref(
            "java/nio/charset/StandardCharsets",
            "UTF_16LE",
            "Ljava/nio/charset/Charset;",
        );
        let arraycopy_ref = cp.add_methodref(
            "java/lang/System",
            "arraycopy",
            "(Ljava/lang/Object;ILjava/lang/Object;II)V",
        );
        let arr_eq_b_ref = cp.add_methodref("java/util/Arrays", "equals", "([BII[BII)Z");
        let arr_eq_c_ref = cp.add_methodref("java/util/Arrays", "equals", "([CII[CII)Z");
        let arr_eq_i_ref = cp.add_methodref("java/util/Arrays", "equals", "([III[III)Z");
        let al_size_ref = cp.add_methodref("java/util/ArrayList", "size", "()I");
        let al_add_ref = cp.add_methodref("java/util/ArrayList", "add", "(Ljava/lang/Object;)Z");
        let al_set_ref = cp.add_methodref(
            "java/util/ArrayList",
            "set",
            "(ILjava/lang/Object;)Ljava/lang/Object;",
        );
        let al_rem_ref = cp.add_methodref("java/util/ArrayList", "remove", "(I)Ljava/lang/Object;");
        let get_res_ref = cp.add_methodref(
            "java/lang/Class",
            "getResourceAsStream",
            "(Ljava/lang/String;)Ljava/io/InputStream;",
        );
        let read_all_ref = cp.add_methodref("java/io/InputStream", "readAllBytes", "()[B");
        let close_ref = cp.add_methodref("java/io/InputStream", "close", "()V");
        let load_byte_blob_ref =
            cp.add_methodref(BRIDGE_CLASS_NAME, "loadByteBlob", "(Ljava/lang/String;)[B");
        let bb_wrap_ref =
            cp.add_methodref("java/nio/ByteBuffer", "wrap", "([B)Ljava/nio/ByteBuffer;");
        let bb_as_long_ref = cp.add_methodref(
            "java/nio/ByteBuffer",
            "asLongBuffer",
            "()Ljava/nio/LongBuffer;",
        );
        let lb_get_ref =
            cp.add_methodref("java/nio/LongBuffer", "get", "([J)Ljava/nio/LongBuffer;");
        let bb_as_dbl_ref = cp.add_methodref(
            "java/nio/ByteBuffer",
            "asDoubleBuffer",
            "()Ljava/nio/DoubleBuffer;",
        );
        let db_get_ref = cp.add_methodref(
            "java/nio/DoubleBuffer",
            "get",
            "([D)Ljava/nio/DoubleBuffer;",
        );
        let concat_write_str_ref = cp.add_methodref(
            BRIDGE_CLASS_NAME,
            "concatWriteStr",
            "([BIILjava/lang/String;)I",
        );
        let concat_new_arr_ref = cp.add_methodref(BRIDGE_CLASS_NAME, "concatNewArray", "(J)[B");

        let obj_cls = cp.add_class("java/lang/Object");
        let str_cls = cp.add_class("java/lang/String");
        let al_cls = cp.add_class("java/util/ArrayList");
        let cs_cls = cp.add_class("java/nio/charset/Charset");
        let byte_arr_cls = cp.add_class("[B");
        let char_arr_cls = cp.add_class("[C");
        let int_arr_cls = cp.add_class("[I");
        let mask32_idx = cp.add_long(0xFFFF_FFFFi64);
        let utf16_bit_idx = cp.add_long(1i64 << 32);

        let m1_name = cp.add_utf8("stringBytes");
        let m1_desc = cp.add_utf8("(Ljava/lang/String;)[B");
        let m2_name = cp.add_utf8("getCharLE");
        let m2_desc = cp.add_utf8("([BI)I");
        let m3_name = cp.add_utf8("loadByteBlob");
        let m3_desc = cp.add_utf8("(Ljava/lang/String;)[B");
        let m4_name = cp.add_utf8("loadIntBlob");
        let m4_desc = cp.add_utf8("(Ljava/lang/String;)[I");
        let m5_name = cp.add_utf8("concatMix");
        let m5_desc = cp.add_utf8("(JLjava/lang/String;)J");
        let m6_name = cp.add_utf8("concatNewArray");
        let m6_desc = cp.add_utf8("(J)[B");
        let m7_name = cp.add_utf8("simpleConcat");
        let m7_desc = cp.add_utf8("(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/String;");
        let m8_name = cp.add_utf8("concatNewString");
        let m8_desc = cp.add_utf8("([BJ)Ljava/lang/String;");
        let m9_name = cp.add_utf8("concatWriteStr");
        let m9_desc = cp.add_utf8("([BIILjava/lang/String;)I");
        let m10_name = cp.add_utf8("concatPrepend");
        let m10_desc = cp.add_utf8("(J[BLjava/lang/String;Ljava/lang/String;)J");
        let m11_name = cp.add_utf8("concatNewArrayWithSuffix");
        let m11_desc = cp.add_utf8("(Ljava/lang/String;J)[B");
        let m12_name = cp.add_utf8("arrayRegionEquals");
        let m12_desc = cp.add_utf8("(Ljava/lang/Object;JLjava/lang/Object;JII)Z");
        let m13_name = cp.add_utf8("stringReplaceUtf16");
        let m13_desc = cp.add_utf8("([BCC)Ljava/lang/String;");
        let m14_name = cp.add_utf8("arrayListPut");
        let m14_desc = cp.add_utf8("(Ljava/util/ArrayList;ILjava/lang/Object;)V");
        let m15_name = cp.add_utf8("arrayListSetSize");
        let m15_desc = cp.add_utf8("(Ljava/util/ArrayList;I)V");
        let m16_name = cp.add_utf8("loadLongBlob");
        let m16_desc = cp.add_utf8("(Ljava/lang/String;)[J");
        let m17_name = cp.add_utf8("loadDoubleBlob");
        let m17_desc = cp.add_utf8("(Ljava/lang/String;)[D");

        let (m1_code, m1_smt) =
            Self::build_string_bytes(str_len_ref, str_char_at_ref, str_cls, byte_arr_cls);
        let m2_code = Self::build_get_char_le();
        let m3_code = Self::build_load_byte_blob(this_cls, get_res_ref, read_all_ref, close_ref);
        let (m4_code, m4_smt) =
            Self::build_load_int_blob(load_byte_blob_ref, str_cls, byte_arr_cls, int_arr_cls);
        let m5_code = Self::build_concat_mix(mask32_idx, utf16_bit_idx, str_valof_ref, str_len_ref);
        let m6_code = Self::build_concat_new_array();
        let m7_code = Self::build_simple_concat(str_valof_ref, str_concat_ref);
        let (m8_code, m8_smt) =
            Self::build_concat_new_string(str_cls, iso_fref, utf16_fref, str_init_cs_ref);
        let (m9_code, m9_smt) = Self::build_concat_write_str(
            iso_fref,
            utf16_fref,
            str_getbytes_ref,
            str_len_ref,
            arraycopy_ref,
            byte_arr_cls,
            str_cls,
            cs_cls,
        );
        let (m10_code, m10_smt) = Self::build_concat_prepend(
            str_valof_ref,
            concat_write_str_ref,
            mask32_idx,
            byte_arr_cls,
            str_cls,
        );
        let m11_code = Self::build_concat_new_array_with_suffix(
            concat_new_arr_ref,
            str_valof_ref,
            concat_write_str_ref,
        );
        let (m12_code, m12_smt) = Self::build_array_region_equals(
            obj_cls,
            byte_arr_cls,
            char_arr_cls,
            int_arr_cls,
            arr_eq_b_ref,
            arr_eq_c_ref,
            arr_eq_i_ref,
        );
        let m13_code =
            Self::build_string_replace_utf16(str_cls, utf16_fref, str_init_cs_ref, str_replace_ref);
        let (m14_code, m14_smt) =
            Self::build_array_list_put(al_cls, obj_cls, al_size_ref, al_add_ref, al_set_ref);
        let (m15_code, m15_smt) = Self::build_array_list_set_size(al_cls, al_size_ref, al_rem_ref);
        let m16_code =
            Self::build_load_long_blob(load_byte_blob_ref, bb_wrap_ref, bb_as_long_ref, lb_get_ref);
        let m17_code = Self::build_load_double_blob(
            load_byte_blob_ref,
            bb_wrap_ref,
            bb_as_dbl_ref,
            db_get_ref,
        );

        let mut out = Vec::new();
        out.extend_from_slice(&0xCAFEBABEu32.to_be_bytes());
        out.extend_from_slice(&0u16.to_be_bytes());
        out.extend_from_slice(&major_version.to_be_bytes());
        cp.write_to(&mut out);
        out.extend_from_slice(&0x0021u16.to_be_bytes());
        out.extend_from_slice(&this_cls.to_be_bytes());
        out.extend_from_slice(&super_cls.to_be_bytes());
        out.extend_from_slice(&0u16.to_be_bytes());
        out.extend_from_slice(&0u16.to_be_bytes());
        out.extend_from_slice(&17u16.to_be_bytes());

        Self::write_method(
            &mut out,
            0x0009,
            m1_name,
            m1_desc,
            code_attr,
            6,
            5,
            &m1_code,
            Some((smt_attr, &m1_smt)),
        );
        Self::write_method(
            &mut out, 0x0009, m2_name, m2_desc, code_attr, 5, 2, &m2_code, None,
        );
        Self::write_method(
            &mut out, 0x0009, m3_name, m3_desc, code_attr, 3, 3, &m3_code, None,
        );
        Self::write_method(
            &mut out,
            0x0009,
            m4_name,
            m4_desc,
            code_attr,
            8,
            6,
            &m4_code,
            Some((smt_attr, &m4_smt)),
        );
        Self::write_method(
            &mut out, 0x0009, m5_name, m5_desc, code_attr, 6, 3, &m5_code, None,
        );
        Self::write_method(
            &mut out, 0x0009, m6_name, m6_desc, code_attr, 4, 2, &m6_code, None,
        );
        Self::write_method(
            &mut out, 0x0009, m7_name, m7_desc, code_attr, 3, 2, &m7_code, None,
        );
        Self::write_method(
            &mut out,
            0x0009,
            m8_name,
            m8_desc,
            code_attr,
            4,
            3,
            &m8_code,
            Some((smt_attr, &m8_smt)),
        );
        Self::write_method(
            &mut out,
            0x0009,
            m9_name,
            m9_desc,
            code_attr,
            6,
            7,
            &m9_code,
            Some((smt_attr, &m9_smt)),
        );
        Self::write_method(
            &mut out,
            0x0009,
            m10_name,
            m10_desc,
            code_attr,
            6,
            7,
            &m10_code,
            Some((smt_attr, &m10_smt)),
        );
        Self::write_method(
            &mut out, 0x0009, m11_name, m11_desc, code_attr, 6, 4, &m11_code, None,
        );
        Self::write_method(
            &mut out,
            0x0009,
            m12_name,
            m12_desc,
            code_attr,
            8,
            11,
            &m12_code,
            Some((smt_attr, &m12_smt)),
        );
        Self::write_method(
            &mut out, 0x0009, m13_name, m13_desc, code_attr, 4, 3, &m13_code, None,
        );
        Self::write_method(
            &mut out,
            0x0009,
            m14_name,
            m14_desc,
            code_attr,
            4,
            3,
            &m14_code,
            Some((smt_attr, &m14_smt)),
        );
        Self::write_method(
            &mut out,
            0x0009,
            m15_name,
            m15_desc,
            code_attr,
            4,
            2,
            &m15_code,
            Some((smt_attr, &m15_smt)),
        );
        Self::write_method(
            &mut out, 0x0009, m16_name, m16_desc, code_attr, 4, 3, &m16_code, None,
        );
        Self::write_method(
            &mut out, 0x0009, m17_name, m17_desc, code_attr, 4, 3, &m17_code, None,
        );

        out.extend_from_slice(&0u16.to_be_bytes());

        EmittedClass::new(BRIDGE_CLASS_NAME.to_string(), out)
    }

    fn build_string_bytes(
        str_len_ref: u16,
        str_char_at_ref: u16,
        str_cls: u16,
        byte_arr_cls: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        let mut code = Vec::new();
        code.push(0x2a);
        code.push(0xb6);
        code.extend_from_slice(&str_len_ref.to_be_bytes());
        code.push(0x3c);
        code.push(0x1b);
        code.push(0x04);
        code.push(0x78);
        code.push(0xbc);
        code.push(8);
        code.push(0x4d);
        code.push(0x03);
        code.push(0x3e);

        let loop_head = code.len();
        code.push(0x1d);
        code.push(0x1b);
        let br_pos = code.len();
        code.push(0xa2);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2a);
        code.push(0x1d);
        code.push(0xb6);
        code.extend_from_slice(&str_char_at_ref.to_be_bytes());
        code.push(0x36);
        code.push(4);

        code.push(0x2c);
        code.push(0x1d);
        code.push(0x04);
        code.push(0x78);
        code.push(0x15);
        code.push(4);
        code.push(0x91);
        code.push(0x54);

        code.push(0x2c);
        code.push(0x1d);
        code.push(0x04);
        code.push(0x78);
        code.push(0x04);
        code.push(0x60);
        code.push(0x15);
        code.push(4);
        code.push(0x10);
        code.push(8);
        code.push(0x7c);
        code.push(0x91);
        code.push(0x54);

        code.push(0x84);
        code.push(3);
        code.push(1);
        let goto_pos = code.len();
        code.push(0xa7);
        let back_delta = (loop_head as isize - goto_pos as isize) as i16;
        code.extend_from_slice(&back_delta.to_be_bytes());

        let loop_end = code.len();
        let fwd_delta = (loop_end as isize - br_pos as isize) as i16;
        code[br_pos + 1..br_pos + 3].copy_from_slice(&fwd_delta.to_be_bytes());
        code.push(0x2c);
        code.push(0xb0);

        let mut smt = Vec::new();
        smt.extend_from_slice(&2u16.to_be_bytes());
        smt.push(255);
        smt.extend_from_slice(&(loop_head as u16).to_be_bytes());
        smt.extend_from_slice(&4u16.to_be_bytes());
        smt.push(7);
        smt.extend_from_slice(&str_cls.to_be_bytes());
        smt.push(1);
        smt.push(7);
        smt.extend_from_slice(&byte_arr_cls.to_be_bytes());
        smt.push(1);
        smt.extend_from_slice(&0u16.to_be_bytes());
        let delta2 = (loop_end - loop_head - 1) as u16;
        smt.push(251);
        smt.extend_from_slice(&delta2.to_be_bytes());

        (code, smt)
    }

    fn build_get_char_le() -> Vec<u8> {
        // Load the low byte from the array and prepare the unsigned mask.
        let mut code = vec![0x2a, 0x1b, 0x33, 0x11];
        code.extend_from_slice(&255i16.to_be_bytes());
        code.push(0x7e);
        code.push(0x2a);
        code.push(0x1b);
        code.push(0x04);
        code.push(0x60);
        code.push(0x33);
        code.push(0x11);
        code.extend_from_slice(&255i16.to_be_bytes());
        code.push(0x7e);
        code.push(0x10);
        code.push(8);
        code.push(0x78);
        code.push(0x80);
        code.push(0xac);
        code
    }

    fn build_load_byte_blob(
        this_cls: u16,
        get_res_ref: u16,
        read_all_ref: u16,
        close_ref: u16,
    ) -> Vec<u8> {
        let mut code = Vec::new();
        if this_cls <= 255 {
            code.push(0x12);
            code.push(this_cls as u8);
        } else {
            code.push(0x13);
            code.extend_from_slice(&this_cls.to_be_bytes());
        }
        code.push(0x2a);
        code.push(0xb6);
        code.extend_from_slice(&get_res_ref.to_be_bytes());
        code.push(0x4c);
        code.push(0x2b);
        code.push(0xb6);
        code.extend_from_slice(&read_all_ref.to_be_bytes());
        code.push(0x4d);
        code.push(0x2b);
        code.push(0xb6);
        code.extend_from_slice(&close_ref.to_be_bytes());
        code.push(0x2c);
        code.push(0xb0);
        code
    }

    fn build_load_int_blob(
        load_byte_blob_ref: u16,
        str_cls: u16,
        byte_arr_cls: u16,
        int_arr_cls: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        let mut code = Vec::new();
        code.push(0x2a);
        code.push(0xb8);
        code.extend_from_slice(&load_byte_blob_ref.to_be_bytes());
        code.push(0x4c);
        code.push(0x2b);
        code.push(0xbe);
        code.push(0x05);
        code.push(0x7a);
        code.push(0x3d);
        code.push(0x1c);
        code.push(0xbc);
        code.push(10);
        code.push(0x4e);
        code.push(0x03);
        code.push(0x36);
        code.push(4);

        let loop_head = code.len();
        code.push(0x15);
        code.push(4);
        code.push(0x1c);
        let br_pos = code.len();
        code.push(0xa2);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(4);
        code.push(0x05);
        code.push(0x78);
        code.push(0x36);
        code.push(5);

        code.push(0x2d);
        code.push(0x15);
        code.push(4);

        code.push(0x2b);
        code.push(0x15);
        code.push(5);
        code.push(0x33);
        code.push(0x11);
        code.extend_from_slice(&255i16.to_be_bytes());
        code.push(0x7e);
        code.push(0x10);
        code.push(24);
        code.push(0x78);

        code.push(0x2b);
        code.push(0x15);
        code.push(5);
        code.push(0x04);
        code.push(0x60);
        code.push(0x33);
        code.push(0x11);
        code.extend_from_slice(&255i16.to_be_bytes());
        code.push(0x7e);
        code.push(0x10);
        code.push(16);
        code.push(0x78);
        code.push(0x80);

        code.push(0x2b);
        code.push(0x15);
        code.push(5);
        code.push(0x05);
        code.push(0x60);
        code.push(0x33);
        code.push(0x11);
        code.extend_from_slice(&255i16.to_be_bytes());
        code.push(0x7e);
        code.push(0x10);
        code.push(8);
        code.push(0x78);
        code.push(0x80);

        code.push(0x2b);
        code.push(0x15);
        code.push(5);
        code.push(0x06);
        code.push(0x60);
        code.push(0x33);
        code.push(0x11);
        code.extend_from_slice(&255i16.to_be_bytes());
        code.push(0x7e);
        code.push(0x80);

        code.push(0x4f);
        code.push(0x84);
        code.push(4);
        code.push(1);
        let goto_pos = code.len();
        code.push(0xa7);
        let back_delta = (loop_head as isize - goto_pos as isize) as i16;
        code.extend_from_slice(&back_delta.to_be_bytes());

        let loop_end = code.len();
        let fwd_delta = (loop_end as isize - br_pos as isize) as i16;
        code[br_pos + 1..br_pos + 3].copy_from_slice(&fwd_delta.to_be_bytes());
        code.push(0x2d);
        code.push(0xb0);

        let mut smt = Vec::new();
        smt.extend_from_slice(&2u16.to_be_bytes());
        smt.push(255);
        smt.extend_from_slice(&(loop_head as u16).to_be_bytes());
        smt.extend_from_slice(&5u16.to_be_bytes());
        smt.push(7);
        smt.extend_from_slice(&str_cls.to_be_bytes());
        smt.push(7);
        smt.extend_from_slice(&byte_arr_cls.to_be_bytes());
        smt.push(1);
        smt.push(7);
        smt.extend_from_slice(&int_arr_cls.to_be_bytes());
        smt.push(1);
        smt.extend_from_slice(&0u16.to_be_bytes());
        let delta2 = (loop_end - loop_head - 1) as u16;
        smt.push(251);
        smt.extend_from_slice(&delta2.to_be_bytes());

        (code, smt)
    }

    fn build_concat_mix(
        mask32_idx: u16,
        utf16_bit_idx: u16,
        str_valof_ref: u16,
        str_len_ref: u16,
    ) -> Vec<u8> {
        let mut code = Vec::new();
        code.push(0x1e);
        code.push(0x14);
        code.extend_from_slice(&mask32_idx.to_be_bytes());
        code.push(0x7f);
        code.push(0x2c);
        code.push(0xb8);
        code.extend_from_slice(&str_valof_ref.to_be_bytes());
        code.push(0xb6);
        code.extend_from_slice(&str_len_ref.to_be_bytes());
        code.push(0x85);
        code.push(0x61);
        code.push(0x14);
        code.extend_from_slice(&utf16_bit_idx.to_be_bytes());
        code.push(0x81);
        code.push(0xad);
        code
    }

    fn build_concat_new_array() -> Vec<u8> {
        vec![0x1e, 0x88, 0x1e, 0x10, 32, 0x7d, 0x88, 0x78, 0xbc, 8, 0xb0]
    }

    fn build_simple_concat(str_valof_ref: u16, str_concat_ref: u16) -> Vec<u8> {
        let mut code = Vec::new();
        code.push(0x2a);
        code.push(0xb8);
        code.extend_from_slice(&str_valof_ref.to_be_bytes());
        code.push(0x2b);
        code.push(0xb8);
        code.extend_from_slice(&str_valof_ref.to_be_bytes());
        code.push(0xb6);
        code.extend_from_slice(&str_concat_ref.to_be_bytes());
        code.push(0xb0);
        code
    }

    fn build_concat_new_string(
        str_cls: u16,
        iso_fref: u16,
        utf16_fref: u16,
        str_init_cs_ref: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        // The upper half of the packed value selects the string coder.
        let mut code = vec![0x1f, 0x10, 32, 0x7d, 0x88];
        let br_pos = code.len();
        code.push(0x9a);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0xbb);
        code.extend_from_slice(&str_cls.to_be_bytes());
        code.push(0x59);
        code.push(0x2a);
        code.push(0xb2);
        code.extend_from_slice(&iso_fref.to_be_bytes());
        code.push(0xb7);
        code.extend_from_slice(&str_init_cs_ref.to_be_bytes());
        code.push(0xb0);

        let utf16_pc = code.len();
        let delta = (utf16_pc as isize - br_pos as isize) as i16;
        code[br_pos + 1..br_pos + 3].copy_from_slice(&delta.to_be_bytes());

        code.push(0xbb);
        code.extend_from_slice(&str_cls.to_be_bytes());
        code.push(0x59);
        code.push(0x2a);
        code.push(0xb2);
        code.extend_from_slice(&utf16_fref.to_be_bytes());
        code.push(0xb7);
        code.extend_from_slice(&str_init_cs_ref.to_be_bytes());
        code.push(0xb0);

        let mut smt = Vec::new();
        smt.extend_from_slice(&1u16.to_be_bytes());
        smt.push(251);
        smt.extend_from_slice(&(utf16_pc as u16).to_be_bytes());
        (code, smt)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_concat_write_str(
        iso_fref: u16,
        utf16_fref: u16,
        str_getbytes_ref: u16,
        str_len_ref: u16,
        arraycopy_ref: u16,
        byte_arr_cls: u16,
        str_cls: u16,
        cs_cls: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        let mut code = Vec::new();
        code.push(0x1c);
        let br_utf16 = code.len();
        code.push(0x9a);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0xb2);
        code.extend_from_slice(&iso_fref.to_be_bytes());
        code.push(0x3a);
        code.push(4);
        let br_after = code.len();
        code.push(0xa7);
        code.extend_from_slice(&0i16.to_be_bytes());

        let utf16_pc = code.len();
        Self::patch_rel16(&mut code, br_utf16, utf16_pc);
        code.push(0xb2);
        code.extend_from_slice(&utf16_fref.to_be_bytes());
        code.push(0x3a);
        code.push(4);

        let after_pc = code.len();
        Self::patch_rel16(&mut code, br_after, after_pc);
        code.push(0x2d);
        code.push(0x19);
        code.push(4);
        code.push(0xb6);
        code.extend_from_slice(&str_getbytes_ref.to_be_bytes());
        code.push(0x3a);
        code.push(5);

        code.push(0x1b);
        code.push(0x2d);
        code.push(0xb6);
        code.extend_from_slice(&str_len_ref.to_be_bytes());
        code.push(0x64);
        code.push(0x36);
        code.push(6);

        code.push(0x19);
        code.push(5);
        code.push(0x03);
        code.push(0x2a);
        code.push(0x15);
        code.push(6);
        code.push(0x1c);
        code.push(0x78);
        code.push(0x19);
        code.push(5);
        code.push(0xbe);
        code.push(0xb8);
        code.extend_from_slice(&arraycopy_ref.to_be_bytes());
        code.push(0x15);
        code.push(6);
        code.push(0xac);

        let mut smt = Vec::new();
        smt.extend_from_slice(&2u16.to_be_bytes());
        Self::push_full_frame(
            &mut smt,
            utf16_pc as u16,
            &[
                VType::Obj(byte_arr_cls),
                VType::Int,
                VType::Int,
                VType::Obj(str_cls),
            ],
        );
        Self::push_full_frame(
            &mut smt,
            (after_pc - utf16_pc - 1) as u16,
            &[
                VType::Obj(byte_arr_cls),
                VType::Int,
                VType::Int,
                VType::Obj(str_cls),
                VType::Obj(cs_cls),
            ],
        );
        (code, smt)
    }

    fn build_concat_prepend(
        str_valof_ref: u16,
        concat_write_str_ref: u16,
        mask32_idx: u16,
        byte_arr_cls: u16,
        str_cls: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        // Unpack the index and coder into locals 5 and 6.
        let mut code = vec![0x1e, 0x88, 0x36, 5, 0x1e, 0x10, 32, 0x7d, 0x88, 0x36, 6];

        code.push(0x2c);
        code.push(0x15);
        code.push(5);
        code.push(0x15);
        code.push(6);
        code.push(0x2d);
        code.push(0xb8);
        code.extend_from_slice(&str_valof_ref.to_be_bytes());
        code.push(0xb8);
        code.extend_from_slice(&concat_write_str_ref.to_be_bytes());
        code.push(0x36);
        code.push(5);

        code.push(0x19);
        code.push(4);
        let br_done = code.len();
        code.push(0xc6);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2c);
        code.push(0x15);
        code.push(5);
        code.push(0x15);
        code.push(6);
        code.push(0x19);
        code.push(4);
        code.push(0xb8);
        code.extend_from_slice(&concat_write_str_ref.to_be_bytes());
        code.push(0x36);
        code.push(5);

        let done_pc = code.len();
        Self::patch_rel16(&mut code, br_done, done_pc);

        code.push(0x15);
        code.push(6);
        code.push(0x85);
        code.push(0x10);
        code.push(32);
        code.push(0x79);
        code.push(0x15);
        code.push(5);
        code.push(0x85);
        code.push(0x14);
        code.extend_from_slice(&mask32_idx.to_be_bytes());
        code.push(0x7f);
        code.push(0x81);
        code.push(0xad);

        let mut smt = Vec::new();
        smt.extend_from_slice(&1u16.to_be_bytes());
        Self::push_full_frame(
            &mut smt,
            done_pc as u16,
            &[
                VType::Long,
                VType::Obj(byte_arr_cls),
                VType::Obj(str_cls),
                VType::Obj(str_cls),
                VType::Int,
                VType::Int,
            ],
        );
        (code, smt)
    }

    fn build_concat_new_array_with_suffix(
        concat_new_arr_ref: u16,
        str_valof_ref: u16,
        concat_write_str_ref: u16,
    ) -> Vec<u8> {
        let mut code = Vec::new();
        code.push(0x1f);
        code.push(0xb8);
        code.extend_from_slice(&concat_new_arr_ref.to_be_bytes());
        code.push(0x4e);

        code.push(0x2d);
        code.push(0x1f);
        code.push(0x88);
        code.push(0x1f);
        code.push(0x10);
        code.push(32);
        code.push(0x7d);
        code.push(0x88);
        code.push(0x2a);
        code.push(0xb8);
        code.extend_from_slice(&str_valof_ref.to_be_bytes());
        code.push(0xb8);
        code.extend_from_slice(&concat_write_str_ref.to_be_bytes());
        code.push(0x57);
        code.push(0x2d);
        code.push(0xb0);
        code
    }

    #[allow(clippy::too_many_arguments)]
    fn build_array_region_equals(
        obj_cls: u16,
        byte_arr_cls: u16,
        char_arr_cls: u16,
        int_arr_cls: u16,
        arr_eq_b_ref: u16,
        arr_eq_c_ref: u16,
        arr_eq_i_ref: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        let mut code = Vec::new();
        let mut to_false: Vec<usize> = Vec::new();

        code.push(0x2a);
        to_false.push(code.len());
        code.push(0xc6);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2d);
        to_false.push(code.len());
        code.push(0xc6);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(6);
        to_false.push(code.len());
        code.push(0x9b);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x1f);
        code.push(0x88);
        code.push(0x10);
        code.push(8);
        code.push(0x64);
        code.push(0x36);
        code.push(8);
        code.push(0x15);
        code.push(8);
        let br_ia_ok = code.len();
        code.push(0x9c);
        code.extend_from_slice(&0i16.to_be_bytes());
        code.push(0x03);
        code.push(0x36);
        code.push(8);

        let ia_ok_pc = code.len();
        Self::patch_rel16(&mut code, br_ia_ok, ia_ok_pc);

        code.push(0x16);
        code.push(4);
        code.push(0x88);
        code.push(0x10);
        code.push(8);
        code.push(0x64);
        code.push(0x36);
        code.push(9);
        code.push(0x15);
        code.push(9);
        let br_ib_ok = code.len();
        code.push(0x9c);
        code.extend_from_slice(&0i16.to_be_bytes());
        code.push(0x03);
        code.push(0x36);
        code.push(9);

        let ib_ok_pc = code.len();
        Self::patch_rel16(&mut code, br_ib_ok, ib_ok_pc);

        code.push(0x2a);
        code.push(0xc1);
        code.extend_from_slice(&byte_arr_cls.to_be_bytes());
        let br_c1 = code.len();
        code.push(0x99);
        code.extend_from_slice(&0i16.to_be_bytes());
        code.push(0x2d);
        code.push(0xc1);
        code.extend_from_slice(&byte_arr_cls.to_be_bytes());
        let br_c2 = code.len();
        code.push(0x99);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(6);
        code.push(0x15);
        code.push(7);
        code.push(0x68);
        code.push(0x36);
        code.push(10);

        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(10);
        code.push(0x60);
        code.push(0x2a);
        code.push(0xc0);
        code.extend_from_slice(&byte_arr_cls.to_be_bytes());
        code.push(0xbe);
        to_false.push(code.len());
        code.push(0xa3);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(10);
        code.push(0x60);
        code.push(0x2d);
        code.push(0xc0);
        code.extend_from_slice(&byte_arr_cls.to_be_bytes());
        code.push(0xbe);
        to_false.push(code.len());
        code.push(0xa3);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2a);
        code.push(0xc0);
        code.extend_from_slice(&byte_arr_cls.to_be_bytes());
        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(10);
        code.push(0x60);
        code.push(0x2d);
        code.push(0xc0);
        code.extend_from_slice(&byte_arr_cls.to_be_bytes());
        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(10);
        code.push(0x60);
        code.push(0xb8);
        code.extend_from_slice(&arr_eq_b_ref.to_be_bytes());
        code.push(0xac);

        let check_char_pc = code.len();
        Self::patch_rel16(&mut code, br_c1, check_char_pc);
        Self::patch_rel16(&mut code, br_c2, check_char_pc);

        code.push(0x2a);
        code.push(0xc1);
        code.extend_from_slice(&char_arr_cls.to_be_bytes());
        let br_i1 = code.len();
        code.push(0x99);
        code.extend_from_slice(&0i16.to_be_bytes());
        code.push(0x2d);
        code.push(0xc1);
        code.extend_from_slice(&char_arr_cls.to_be_bytes());
        let br_i2 = code.len();
        code.push(0x99);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(8);
        code.push(0x04);
        code.push(0x7a);
        code.push(0x36);
        code.push(8);
        code.push(0x15);
        code.push(9);
        code.push(0x04);
        code.push(0x7a);
        code.push(0x36);
        code.push(9);

        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0x2a);
        code.push(0xc0);
        code.extend_from_slice(&char_arr_cls.to_be_bytes());
        code.push(0xbe);
        to_false.push(code.len());
        code.push(0xa3);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0x2d);
        code.push(0xc0);
        code.extend_from_slice(&char_arr_cls.to_be_bytes());
        code.push(0xbe);
        to_false.push(code.len());
        code.push(0xa3);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2a);
        code.push(0xc0);
        code.extend_from_slice(&char_arr_cls.to_be_bytes());
        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0x2d);
        code.push(0xc0);
        code.extend_from_slice(&char_arr_cls.to_be_bytes());
        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0xb8);
        code.extend_from_slice(&arr_eq_c_ref.to_be_bytes());
        code.push(0xac);

        let check_int_pc = code.len();
        Self::patch_rel16(&mut code, br_i1, check_int_pc);
        Self::patch_rel16(&mut code, br_i2, check_int_pc);

        code.push(0x2a);
        code.push(0xc1);
        code.extend_from_slice(&int_arr_cls.to_be_bytes());
        to_false.push(code.len());
        code.push(0x99);
        code.extend_from_slice(&0i16.to_be_bytes());
        code.push(0x2d);
        code.push(0xc1);
        code.extend_from_slice(&int_arr_cls.to_be_bytes());
        to_false.push(code.len());
        code.push(0x99);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(8);
        code.push(0x05);
        code.push(0x7a);
        code.push(0x36);
        code.push(8);
        code.push(0x15);
        code.push(9);
        code.push(0x05);
        code.push(0x7a);
        code.push(0x36);
        code.push(9);

        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0x2a);
        code.push(0xc0);
        code.extend_from_slice(&int_arr_cls.to_be_bytes());
        code.push(0xbe);
        to_false.push(code.len());
        code.push(0xa3);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0x2d);
        code.push(0xc0);
        code.extend_from_slice(&int_arr_cls.to_be_bytes());
        code.push(0xbe);
        to_false.push(code.len());
        code.push(0xa3);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2a);
        code.push(0xc0);
        code.extend_from_slice(&int_arr_cls.to_be_bytes());
        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(8);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0x2d);
        code.push(0xc0);
        code.extend_from_slice(&int_arr_cls.to_be_bytes());
        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(9);
        code.push(0x15);
        code.push(6);
        code.push(0x60);
        code.push(0xb8);
        code.extend_from_slice(&arr_eq_i_ref.to_be_bytes());
        code.push(0xac);

        let ret_false_pc = code.len();
        for bp in to_false {
            Self::patch_rel16(&mut code, bp, ret_false_pc);
        }
        code.push(0x03);
        code.push(0xac);

        let base_locals = [
            VType::Obj(obj_cls),
            VType::Long,
            VType::Obj(obj_cls),
            VType::Long,
            VType::Int,
            VType::Int,
        ];
        let ia_locals = [
            VType::Obj(obj_cls),
            VType::Long,
            VType::Obj(obj_cls),
            VType::Long,
            VType::Int,
            VType::Int,
            VType::Int,
        ];
        let iab_locals = [
            VType::Obj(obj_cls),
            VType::Long,
            VType::Obj(obj_cls),
            VType::Long,
            VType::Int,
            VType::Int,
            VType::Int,
            VType::Int,
        ];

        let mut smt = Vec::new();
        smt.extend_from_slice(&5u16.to_be_bytes());
        Self::push_full_frame(&mut smt, ia_ok_pc as u16, &ia_locals);
        Self::push_full_frame(&mut smt, (ib_ok_pc - ia_ok_pc - 1) as u16, &iab_locals);
        Self::push_full_frame(&mut smt, (check_char_pc - ib_ok_pc - 1) as u16, &iab_locals);
        Self::push_full_frame(
            &mut smt,
            (check_int_pc - check_char_pc - 1) as u16,
            &iab_locals,
        );
        Self::push_full_frame(
            &mut smt,
            (ret_false_pc - check_int_pc - 1) as u16,
            &base_locals,
        );

        (code, smt)
    }

    fn build_string_replace_utf16(
        str_cls: u16,
        utf16_fref: u16,
        str_init_cs_ref: u16,
        str_replace_ref: u16,
    ) -> Vec<u8> {
        let mut code = Vec::new();
        code.push(0xbb);
        code.extend_from_slice(&str_cls.to_be_bytes());
        code.push(0x59);
        code.push(0x2a);
        code.push(0xb2);
        code.extend_from_slice(&utf16_fref.to_be_bytes());
        code.push(0xb7);
        code.extend_from_slice(&str_init_cs_ref.to_be_bytes());
        code.push(0x1b);
        code.push(0x1c);
        code.push(0xb6);
        code.extend_from_slice(&str_replace_ref.to_be_bytes());
        code.push(0xb0);
        code
    }

    fn build_array_list_put(
        al_cls: u16,
        obj_cls: u16,
        al_size_ref: u16,
        al_add_ref: u16,
        al_set_ref: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        let mut code = Vec::new();
        let loop_pc = code.len();
        code.push(0x2a);
        code.push(0xb6);
        code.extend_from_slice(&al_size_ref.to_be_bytes());
        code.push(0x1b);
        let br_after_loop = code.len();
        code.push(0xa2);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2a);
        code.push(0x01);
        code.push(0xb6);
        code.extend_from_slice(&al_add_ref.to_be_bytes());
        code.push(0x57);
        let back_pos = code.len();
        code.push(0xa7);
        code.extend_from_slice(&0i16.to_be_bytes());
        Self::patch_rel16(&mut code, back_pos, loop_pc);

        let after_loop_pc = code.len();
        Self::patch_rel16(&mut code, br_after_loop, after_loop_pc);
        code.push(0x1b);
        code.push(0x2a);
        code.push(0xb6);
        code.extend_from_slice(&al_size_ref.to_be_bytes());
        let br_set = code.len();
        code.push(0xa0);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2a);
        code.push(0x2c);
        code.push(0xb6);
        code.extend_from_slice(&al_add_ref.to_be_bytes());
        code.push(0x57);
        code.push(0xb1);

        let set_pc = code.len();
        Self::patch_rel16(&mut code, br_set, set_pc);
        code.push(0x2a);
        code.push(0x1b);
        code.push(0x2c);
        code.push(0xb6);
        code.extend_from_slice(&al_set_ref.to_be_bytes());
        code.push(0x57);
        code.push(0xb1);

        let locals = [VType::Obj(al_cls), VType::Int, VType::Obj(obj_cls)];
        let mut smt = Vec::new();
        smt.extend_from_slice(&3u16.to_be_bytes());
        Self::push_full_frame(&mut smt, loop_pc as u16, &locals);
        Self::push_full_frame(&mut smt, (after_loop_pc - loop_pc - 1) as u16, &locals);
        Self::push_full_frame(&mut smt, (set_pc - after_loop_pc - 1) as u16, &locals);
        (code, smt)
    }

    fn build_array_list_set_size(
        al_cls: u16,
        al_size_ref: u16,
        al_rem_ref: u16,
    ) -> (Vec<u8>, Vec<u8>) {
        let mut code = Vec::new();
        let loop_pc = code.len();
        code.push(0x2a);
        code.push(0xb6);
        code.extend_from_slice(&al_size_ref.to_be_bytes());
        code.push(0x1b);
        let br_done = code.len();
        code.push(0xa4);
        code.extend_from_slice(&0i16.to_be_bytes());

        code.push(0x2a);
        code.push(0x2a);
        code.push(0xb6);
        code.extend_from_slice(&al_size_ref.to_be_bytes());
        code.push(0x04);
        code.push(0x64);
        code.push(0xb6);
        code.extend_from_slice(&al_rem_ref.to_be_bytes());
        code.push(0x57);
        let back_pos = code.len();
        code.push(0xa7);
        code.extend_from_slice(&0i16.to_be_bytes());
        Self::patch_rel16(&mut code, back_pos, loop_pc);

        let done_pc = code.len();
        Self::patch_rel16(&mut code, br_done, done_pc);
        code.push(0xb1);

        let locals = [VType::Obj(al_cls), VType::Int];
        let mut smt = Vec::new();
        smt.extend_from_slice(&2u16.to_be_bytes());
        Self::push_full_frame(&mut smt, loop_pc as u16, &locals);
        Self::push_full_frame(&mut smt, (done_pc - loop_pc - 1) as u16, &locals);
        (code, smt)
    }

    fn build_load_long_blob(
        load_byte_blob_ref: u16,
        bb_wrap_ref: u16,
        bb_as_long_ref: u16,
        lb_get_ref: u16,
    ) -> Vec<u8> {
        let mut code = Vec::new();
        code.push(0x2a);
        code.push(0xb8);
        code.extend_from_slice(&load_byte_blob_ref.to_be_bytes());
        code.push(0x4c);
        code.push(0x2b);
        code.push(0xbe);
        code.push(0x06);
        code.push(0x7a);
        code.push(0xbc);
        code.push(11);
        code.push(0x4d);
        code.push(0x2b);
        code.push(0xb8);
        code.extend_from_slice(&bb_wrap_ref.to_be_bytes());
        code.push(0xb6);
        code.extend_from_slice(&bb_as_long_ref.to_be_bytes());
        code.push(0x2c);
        code.push(0xb6);
        code.extend_from_slice(&lb_get_ref.to_be_bytes());
        code.push(0x57);
        code.push(0x2c);
        code.push(0xb0);
        code
    }

    fn build_load_double_blob(
        load_byte_blob_ref: u16,
        bb_wrap_ref: u16,
        bb_as_dbl_ref: u16,
        db_get_ref: u16,
    ) -> Vec<u8> {
        let mut code = Vec::new();
        code.push(0x2a);
        code.push(0xb8);
        code.extend_from_slice(&load_byte_blob_ref.to_be_bytes());
        code.push(0x4c);
        code.push(0x2b);
        code.push(0xbe);
        code.push(0x06);
        code.push(0x7a);
        code.push(0xbc);
        code.push(7);
        code.push(0x4d);
        code.push(0x2b);
        code.push(0xb8);
        code.extend_from_slice(&bb_wrap_ref.to_be_bytes());
        code.push(0xb6);
        code.extend_from_slice(&bb_as_dbl_ref.to_be_bytes());
        code.push(0x2c);
        code.push(0xb6);
        code.extend_from_slice(&db_get_ref.to_be_bytes());
        code.push(0x57);
        code.push(0x2c);
        code.push(0xb0);
        code
    }

    fn patch_rel16(code: &mut [u8], br_pos: usize, target_pc: usize) {
        let delta = (target_pc as isize - br_pos as isize) as i16;
        code[br_pos + 1..br_pos + 3].copy_from_slice(&delta.to_be_bytes());
    }

    fn push_full_frame(smt: &mut Vec<u8>, offset_delta: u16, locals: &[VType]) {
        smt.push(255);
        smt.extend_from_slice(&offset_delta.to_be_bytes());
        smt.extend_from_slice(&(locals.len() as u16).to_be_bytes());
        for loc in locals {
            match *loc {
                VType::Int => smt.push(1),
                VType::Long => smt.push(4),
                VType::Obj(cidx) => {
                    smt.push(7);
                    smt.extend_from_slice(&cidx.to_be_bytes());
                }
            }
        }
        smt.extend_from_slice(&0u16.to_be_bytes());
    }

    #[allow(clippy::too_many_arguments)]
    fn write_method(
        out: &mut Vec<u8>,
        access_flags: u16,
        name_idx: u16,
        desc_idx: u16,
        code_attr_idx: u16,
        max_stack: u16,
        max_locals: u16,
        code: &[u8],
        smt: Option<(u16, &[u8])>,
    ) {
        out.extend_from_slice(&access_flags.to_be_bytes());
        out.extend_from_slice(&name_idx.to_be_bytes());
        out.extend_from_slice(&desc_idx.to_be_bytes());
        out.extend_from_slice(&1u16.to_be_bytes());

        let mut code_body = Vec::new();
        code_body.extend_from_slice(&max_stack.to_be_bytes());
        code_body.extend_from_slice(&max_locals.to_be_bytes());
        code_body.extend_from_slice(&(code.len() as u32).to_be_bytes());
        code_body.extend_from_slice(code);
        code_body.extend_from_slice(&0u16.to_be_bytes());
        if let Some((smt_idx, smt_bytes)) = smt {
            code_body.extend_from_slice(&1u16.to_be_bytes());
            code_body.extend_from_slice(&smt_idx.to_be_bytes());
            code_body.extend_from_slice(&(smt_bytes.len() as u32).to_be_bytes());
            code_body.extend_from_slice(smt_bytes);
        } else {
            code_body.extend_from_slice(&0u16.to_be_bytes());
        }

        out.extend_from_slice(&code_attr_idx.to_be_bytes());
        out.extend_from_slice(&(code_body.len() as u32).to_be_bytes());
        out.extend_from_slice(&code_body);
    }
}

#[derive(Clone, Copy)]
enum VType {
    Int,
    Long,
    Obj(u16),
}
