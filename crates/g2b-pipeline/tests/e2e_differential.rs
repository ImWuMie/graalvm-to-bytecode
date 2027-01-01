use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use g2b_binary::{MapSymbolProvider, SymbolProvider};
use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    BinaryOp, ClassFilter, EmbeddedResource, FieldSpec, InvokeKind, JavaType, JirBlock, JirClass,
    JirExpr, JirLocal, JirMethod, JirModule, JirStmt, JirTerminator, LiftOptions, MethodSignature,
    StaticInitValue,
};
use g2b_jvm::JarPackager;
use g2b_pipeline::LiftPipeline;

fn run_differential_suite(
    pe_path: &Path,
    jar_tag: &str,
    arg_sets: &[&[&str]],
    min_lambda_indys: usize,
) {
    let java25 = env::var("G2B_TEST_JAVA").unwrap_or_else(|_| "java".to_string());
    let out_jar_25 = env::temp_dir().join(format!("g2b_e2e_{jar_tag}_25.jar"));

    let opts25 = LiftOptions::new(ClassFilter::default_app_filter(), true, None);
    let report = LiftPipeline::lift_to_jar(pe_path, &out_jar_25, &opts25)
        .expect("strict lift (default target) failed");
    assert!(
        report.get_diagnostics().is_empty(),
        "expected zero diagnostics, got {:?}",
        report.get_diagnostics()
    );
    assert!(
        report.get_lambda_indy_count() >= min_lambda_indys,
        "expected at least {min_lambda_indys} invokedynamic lambdas, got {}",
        report.get_lambda_indy_count()
    );

    let summary = LiftPipeline::verify_jar(&out_jar_25).expect("static jar verification failed");
    assert!(summary.get_class_count() >= 1);

    let mut targets: Vec<(String, PathBuf)> = vec![(java25, out_jar_25)];
    if let Ok(java21) = env::var("G2B_TEST_JAVA21") {
        let out_jar_21 = env::temp_dir().join(format!("g2b_e2e_{jar_tag}_21.jar"));
        let opts21 = LiftOptions::new(ClassFilter::default_app_filter(), true, Some(21));
        let report21 = LiftPipeline::lift_to_jar(pe_path, &out_jar_21, &opts21)
            .expect("strict lift (JDK 21 target) failed");
        assert!(report21.get_diagnostics().is_empty());
        assert_eq!(report21.get_classfile_major_version(), 65);
        targets.push((java21, out_jar_21));
    }

    for args in arg_sets {
        let pe_out = Command::new(pe_path)
            .args(*args)
            .output()
            .expect("failed to execute original PE");
        for (java_bin, jar_path) in &targets {
            let jar_out = Command::new(java_bin)
                .arg("-Xverify:all")
                .arg("-jar")
                .arg(jar_path)
                .args(*args)
                .output()
                .expect("failed to execute lifted jar");
            assert_eq!(
                pe_out.status.code(),
                jar_out.status.code(),
                "exit code mismatch for {jar_tag} args={args:?} java={java_bin}"
            );
            assert_eq!(
                String::from_utf8_lossy(&pe_out.stdout),
                String::from_utf8_lossy(&jar_out.stdout),
                "stdout mismatch for {jar_tag} args={args:?} java={java_bin}"
            );
        }
    }
}

#[test]
fn differential_pe_vs_lifted_jar_when_configured() {
    let Ok(pe_path_str) = env::var("G2B_TEST_PE") else {
        return;
    };
    let pe_path = PathBuf::from(&pe_path_str);
    assert!(
        pe_path.exists(),
        "G2B_TEST_PE does not exist: {pe_path_str}"
    );
    run_differential_suite(
        &pe_path,
        "m1",
        &[
            &[],
            &["5", "12"],
            &["15", "3"],
            &["12abc3", "45"],
            &["中文123xyz4", "19"],
        ],
        0,
    );
}

#[test]
fn differential_m2_oop_when_configured() {
    let Ok(pe_path_str) = env::var("G2B_TEST_PE_M2") else {
        return;
    };
    let pe_path = PathBuf::from(&pe_path_str);
    assert!(
        pe_path.exists(),
        "G2B_TEST_PE_M2 does not exist: {pe_path_str}"
    );
    run_differential_suite(
        &pe_path,
        "m2",
        &[
            &[],
            &["7", "0", "beta"],
            &["-5", "3", "unknown"],
            &["10", "4", "alpha"],
        ],
        0,
    );
}

#[test]
fn differential_m3_lambda_when_configured() {
    let Ok(pe_path_str) = env::var("G2B_TEST_PE_M3") else {
        return;
    };
    let pe_path = PathBuf::from(&pe_path_str);
    assert!(
        pe_path.exists(),
        "G2B_TEST_PE_M3 does not exist: {pe_path_str}"
    );
    run_differential_suite(
        &pe_path,
        "m3",
        &[&[], &["25", "9"], &["100", "7"], &["0", "0"]],
        1,
    );
}

#[test]
fn differential_m4_jdk_when_configured() {
    let Ok(pe_path_str) = env::var("G2B_TEST_PE_M4") else {
        return;
    };
    let pe_path = PathBuf::from(&pe_path_str);
    assert!(
        pe_path.exists(),
        "G2B_TEST_PE_M4 does not exist: {pe_path_str}"
    );
    run_differential_suite(
        &pe_path,
        "m4",
        &[
            &[],
            &["11", "hello-beta-world"],
            &["42", "rust-graalvm-jvm"],
            &["3", "short"],
        ],
        0,
    );
}

#[test]
fn heap_blob_hydration_and_symbol_json_roundtrip() {
    let sym_path = env::temp_dir().join("g2b_test_symbols.json");
    fs::write(
        &sym_path,
        r#"{"0x140001000": "Demo.entry", "0x140001200": "Demo.helper"}"#,
    )
    .unwrap();
    let provider = MapSymbolProvider::from_json_file(&sym_path).unwrap();
    assert_eq!(provider.resolve_address(0x140001000), Some("Demo.entry"));
    assert_eq!(provider.find_by_name("Demo.helper"), Some(0x140001200));

    let blob_vals: [i32; 4] = [100, 200, 300, 42];
    let mut raw = Vec::new();
    for v in blob_vals {
        raw.extend_from_slice(&v.to_be_bytes());
    }
    let res_name = "META-INF/g2b/blob_test.bin".to_string();

    let field = FieldSpec::new(
        "DATA".into(),
        JavaType::Array(Box::new(JavaType::Int)),
        true,
        0x0009,
        0,
        Some(StaticInitValue::HeapBlob {
            resource_name: res_name.clone(),
            elem_type: JavaType::Int,
        }),
    );

    let main_sig = MethodSignature::new(
        vec![JavaType::Array(Box::new(JavaType::Object(
            "java/lang/String".into(),
        )))],
        JavaType::Void,
        true,
    );
    let locals = vec![
        JirLocal::new(
            LocalId(0),
            "args".into(),
            JavaType::Array(Box::new(JavaType::Object("java/lang/String".into()))),
            true,
        ),
        JirLocal::new(
            LocalId(1),
            "arr".into(),
            JavaType::Array(Box::new(JavaType::Int)),
            false,
        ),
        JirLocal::new(LocalId(2), "sum".into(), JavaType::Int, false),
    ];
    let blk = JirBlock::new(
        BlockId(0),
        0,
        vec![
            JirStmt::Assign {
                dst: LocalId(1),
                expr: JirExpr::LoadStatic {
                    owner: "BlobMain".into(),
                    name: "DATA".into(),
                    desc: "[I".into(),
                    java_type: JavaType::Array(Box::new(JavaType::Int)),
                },
            },
            JirStmt::Assign {
                dst: LocalId(2),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::LoadArray {
                        array: Box::new(JirExpr::Local(
                            LocalId(1),
                            JavaType::Array(Box::new(JavaType::Int)),
                        )),
                        index: Box::new(JirExpr::ConstInt(0)),
                        elem_type: JavaType::Int,
                    }),
                    rhs: Box::new(JirExpr::LoadArray {
                        array: Box::new(JirExpr::Local(
                            LocalId(1),
                            JavaType::Array(Box::new(JavaType::Int)),
                        )),
                        index: Box::new(JirExpr::ConstInt(3)),
                        elem_type: JavaType::Int,
                    }),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/io/PrintStream".into(),
                name: "println".into(),
                desc: "(I)V".into(),
                args: vec![
                    JirExpr::LoadStatic {
                        owner: "java/lang/System".into(),
                        name: "out".into(),
                        desc: "Ljava/io/PrintStream;".into(),
                        java_type: JavaType::Object("java/io/PrintStream".into()),
                    },
                    JirExpr::Local(LocalId(2), JavaType::Int),
                ],
                return_type: JavaType::Void,
            },
        ],
        JirTerminator::Return(None),
    );
    let main_method = JirMethod::new(
        "main".into(),
        main_sig,
        0x0009,
        0,
        locals,
        vec![blk],
        Vec::new(),
        true,
    );
    let cls = JirClass::new(
        "BlobMain".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("BlobMain.java".into()),
        0x0021,
        vec![field],
        vec![main_method],
    );
    let module = JirModule::new(
        65,
        Some("BlobMain".into()),
        vec![cls],
        vec![EmbeddedResource::new(res_name, raw)],
        true,
        Vec::new(),
    );

    let out_jar = env::temp_dir().join("g2b_blob_test.jar");
    let summary = JarPackager::emit_module_to_jar(&module, &out_jar).unwrap();
    assert_eq!(summary.get_class_count(), 2);

    if let Ok(java_bin) = env::var("G2B_TEST_JAVA") {
        let out = Command::new(java_bin)
            .arg("-Xverify:all")
            .arg("-jar")
            .arg(&out_jar)
            .output()
            .expect("failed to run blob test jar");
        assert!(
            out.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "142");
    }
}

#[test]
fn long_double_blobs_and_64kb_outliner_hotspot_e2e() {
    let long_vals: [i64; 3] = [0x1234_5678_9ABC_DEF0i64, -42, 7];
    let mut long_raw = Vec::with_capacity(long_vals.len() * 8);
    for v in long_vals {
        long_raw.extend_from_slice(&v.to_be_bytes());
    }
    let long_res = "META-INF/g2b/test_longs.bin".to_string();

    let dbl_vals: [f64; 3] = [3.25, -1.5, 0.25];
    let mut dbl_raw = Vec::with_capacity(dbl_vals.len() * 8);
    for v in dbl_vals {
        dbl_raw.extend_from_slice(&v.to_bits().to_be_bytes());
    }
    let dbl_res = "META-INF/g2b/test_dbls.bin".to_string();

    let f_long = FieldSpec::new(
        "LONGS".into(),
        JavaType::Array(Box::new(JavaType::Long)),
        true,
        0x0009,
        0,
        Some(StaticInitValue::HeapBlob {
            resource_name: long_res.clone(),
            elem_type: JavaType::Long,
        }),
    );
    let f_dbl = FieldSpec::new(
        "DBLS".into(),
        JavaType::Array(Box::new(JavaType::Double)),
        true,
        0x0009,
        8,
        Some(StaticInitValue::HeapBlob {
            resource_name: dbl_res.clone(),
            elem_type: JavaType::Double,
        }),
    );

    let mut expected_acc: i32 = 42;
    let mut huge_stmts = vec![JirStmt::Assign {
        dst: LocalId(1),
        expr: JirExpr::Local(LocalId(0), JavaType::Int),
    }];
    for i in 1..8500i32 {
        let mul_c = 31 + (i % 97);
        let xor_c = 100_000 + i;
        expected_acc = expected_acc.wrapping_mul(mul_c) ^ xor_c;
        huge_stmts.push(JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Xor,
                lhs: Box::new(JirExpr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(mul_c)),
                    java_type: JavaType::Int,
                }),
                rhs: Box::new(JirExpr::ConstInt(xor_c)),
                java_type: JavaType::Int,
            },
        });
    }
    let huge_method = JirMethod::new(
        "hugeCalc".into(),
        MethodSignature::new(vec![JavaType::Int], JavaType::Int, true),
        0x0009,
        0,
        vec![
            JirLocal::new(LocalId(0), "x".into(), JavaType::Int, true),
            JirLocal::new(LocalId(1), "acc".into(), JavaType::Int, false),
        ],
        vec![JirBlock::new(
            BlockId(0),
            0,
            huge_stmts,
            JirTerminator::Return(Some(JirExpr::Local(LocalId(1), JavaType::Int))),
        )],
        Vec::new(),
        false,
    );

    let main_sig = MethodSignature::new(
        vec![JavaType::Array(Box::new(JavaType::Object(
            "java/lang/String".into(),
        )))],
        JavaType::Void,
        true,
    );
    let ps_ty = JavaType::Object("java/io/PrintStream".into());
    let sys_out = JirExpr::LoadStatic {
        owner: "java/lang/System".into(),
        name: "out".into(),
        desc: "Ljava/io/PrintStream;".into(),
        java_type: ps_ty,
    };
    let main_blk = JirBlock::new(
        BlockId(0),
        0,
        vec![
            JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/io/PrintStream".into(),
                name: "println".into(),
                desc: "(J)V".into(),
                args: vec![
                    sys_out.clone(),
                    JirExpr::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(JirExpr::LoadArray {
                            array: Box::new(JirExpr::LoadStatic {
                                owner: "OptE2eMain".into(),
                                name: "LONGS".into(),
                                desc: "[J".into(),
                                java_type: JavaType::Array(Box::new(JavaType::Long)),
                            }),
                            index: Box::new(JirExpr::ConstInt(0)),
                            elem_type: JavaType::Long,
                        }),
                        rhs: Box::new(JirExpr::LoadArray {
                            array: Box::new(JirExpr::LoadStatic {
                                owner: "OptE2eMain".into(),
                                name: "LONGS".into(),
                                desc: "[J".into(),
                                java_type: JavaType::Array(Box::new(JavaType::Long)),
                            }),
                            index: Box::new(JirExpr::ConstInt(1)),
                            elem_type: JavaType::Long,
                        }),
                        java_type: JavaType::Long,
                    },
                ],
                return_type: JavaType::Void,
            },
            JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/io/PrintStream".into(),
                name: "println".into(),
                desc: "(D)V".into(),
                args: vec![
                    sys_out.clone(),
                    JirExpr::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(JirExpr::LoadArray {
                            array: Box::new(JirExpr::LoadStatic {
                                owner: "OptE2eMain".into(),
                                name: "DBLS".into(),
                                desc: "[D".into(),
                                java_type: JavaType::Array(Box::new(JavaType::Double)),
                            }),
                            index: Box::new(JirExpr::ConstInt(0)),
                            elem_type: JavaType::Double,
                        }),
                        rhs: Box::new(JirExpr::LoadArray {
                            array: Box::new(JirExpr::LoadStatic {
                                owner: "OptE2eMain".into(),
                                name: "DBLS".into(),
                                desc: "[D".into(),
                                java_type: JavaType::Array(Box::new(JavaType::Double)),
                            }),
                            index: Box::new(JirExpr::ConstInt(1)),
                            elem_type: JavaType::Double,
                        }),
                        java_type: JavaType::Double,
                    },
                ],
                return_type: JavaType::Void,
            },
            JirStmt::Invoke {
                dst: Some(LocalId(1)),
                kind: InvokeKind::Static,
                owner: "OptE2eMain".into(),
                name: "hugeCalc".into(),
                desc: "(I)I".into(),
                args: vec![JirExpr::ConstInt(42)],
                return_type: JavaType::Int,
            },
            JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "java/io/PrintStream".into(),
                name: "println".into(),
                desc: "(I)V".into(),
                args: vec![sys_out, JirExpr::Local(LocalId(1), JavaType::Int)],
                return_type: JavaType::Void,
            },
        ],
        JirTerminator::Return(None),
    );
    let main_method = JirMethod::new(
        "main".into(),
        main_sig,
        0x0009,
        0,
        vec![
            JirLocal::new(
                LocalId(0),
                "args".into(),
                JavaType::Array(Box::new(JavaType::Object("java/lang/String".into()))),
                true,
            ),
            JirLocal::new(LocalId(1), "r".into(), JavaType::Int, false),
        ],
        vec![main_blk],
        Vec::new(),
        true,
    );

    let cls = JirClass::new(
        "OptE2eMain".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("OptE2eMain.java".into()),
        0x0021,
        vec![f_long, f_dbl],
        vec![huge_method, main_method],
    );
    let module = JirModule::new(
        65,
        Some("OptE2eMain".into()),
        vec![cls],
        vec![
            EmbeddedResource::new(long_res, long_raw),
            EmbeddedResource::new(dbl_res, dbl_raw),
        ],
        true,
        Vec::new(),
    );

    let out_jar = env::temp_dir().join("g2b_opt_outline_blob_e2e.jar");
    let summary = JarPackager::emit_module_to_jar(&module, &out_jar).unwrap();
    assert_eq!(summary.get_class_count(), 2);

    let expected_out = format!(
        "{}\n{}\n{}",
        long_vals[0] + long_vals[1],
        dbl_vals[0] + dbl_vals[1],
        expected_acc
    );
    for env_key in ["G2B_TEST_JAVA", "G2B_TEST_JAVA21"] {
        if let Ok(java_bin) = env::var(env_key) {
            let out = Command::new(java_bin)
                .arg("-Xverify:all")
                .arg("-jar")
                .arg(&out_jar)
                .output()
                .expect("failed to run opt e2e jar");
            assert!(
                out.status.success(),
                "stderr ({env_key}): {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let actual = String::from_utf8_lossy(&out.stdout)
                .replace("\r\n", "\n")
                .trim()
                .to_string();
            assert_eq!(actual, expected_out, "output mismatch on {env_key}");
        }
    }
}
