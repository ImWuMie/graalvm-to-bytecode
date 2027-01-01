use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    BinaryOp, FieldSpec, JavaType, JirBlock, JirClass, JirCmp, JirExceptionHandler, JirExpr,
    JirLocal, JirMethod, JirStmt, JirTerminator, LambdaDesugarInfo, MethodSignature,
    StaticInitValue, UnaryOp,
};
use g2b_jvm::{ClassEmitter, StaticClassVerifier, SvmJdkBridgeEmitter};
use g2b_svm::HeapGraphValue;

#[test]
fn emit_and_verify_bridge_class() {
    let bridge = SvmJdkBridgeEmitter::emit(65);
    let (major, methods) =
        StaticClassVerifier::verify_one(bridge.get_internal_name(), bridge.get_bytes()).unwrap();
    assert_eq!(major, 65);
    assert_eq!(methods, 17);
}

#[test]
fn emit_and_verify_new_instance_and_rounding_ops() {
    let sig = MethodSignature::new(vec![JavaType::Double, JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "x".into(), JavaType::Double, true),
        JirLocal::new(LocalId(1), "cap".into(), JavaType::Int, true),
        JirLocal::new(
            LocalId(2),
            "list".into(),
            JavaType::Object("java/util/ArrayList".into()),
            false,
        ),
        JirLocal::new(LocalId(3), "r".into(), JavaType::Double, false),
    ];
    let blk = JirBlock::new(
        BlockId(0),
        0x4000,
        vec![
            JirStmt::NewInstance {
                dst: Some(LocalId(2)),
                class_name: "java/util/ArrayList".into(),
                desc: "(I)V".into(),
                args: vec![JirExpr::Local(LocalId(1), JavaType::Int)],
            },
            JirStmt::Assign {
                dst: LocalId(3),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::Unary {
                        op: UnaryOp::Floor,
                        operand: Box::new(JirExpr::Local(LocalId(0), JavaType::Double)),
                        java_type: JavaType::Double,
                    }),
                    rhs: Box::new(JirExpr::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(JirExpr::Unary {
                            op: UnaryOp::Ceil,
                            operand: Box::new(JirExpr::Local(LocalId(0), JavaType::Double)),
                            java_type: JavaType::Double,
                        }),
                        rhs: Box::new(JirExpr::Unary {
                            op: UnaryOp::Rint,
                            operand: Box::new(JirExpr::Local(LocalId(0), JavaType::Double)),
                            java_type: JavaType::Double,
                        }),
                        java_type: JavaType::Double,
                    }),
                    java_type: JavaType::Double,
                },
            },
        ],
        JirTerminator::Return(Some(JirExpr::Unary {
            op: UnaryOp::D2I,
            operand: Box::new(JirExpr::Local(LocalId(3), JavaType::Double)),
            java_type: JavaType::Int,
        })),
    );
    let m = JirMethod::new(
        "compute".into(),
        sig,
        0x0009,
        0x4000,
        locals,
        vec![blk],
        Vec::new(),
        false,
    );
    let cls = JirClass::new(
        "TestM4New".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("TestM4New.java".into()),
        0x0021,
        Vec::new(),
        vec![m],
    );
    let emitted = ClassEmitter::emit_class(&cls, 65).unwrap();
    let (major, method_count) =
        StaticClassVerifier::verify_one(emitted.get_internal_name(), emitted.get_bytes()).unwrap();
    assert_eq!(major, 65);
    assert_eq!(method_count, 2);
}

#[test]
fn emit_and_verify_class_with_clinit_and_indy_lambda() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "p0".into(), JavaType::Int, true),
        JirLocal::new(
            LocalId(1),
            "fn0".into(),
            JavaType::Object("java/util/function/IntUnaryOperator".into()),
            false,
        ),
        JirLocal::new(LocalId(2), "res".into(), JavaType::Int, false),
    ];

    let lambda_info = LambdaDesugarInfo::new(
        "java/util/function/IntUnaryOperator".into(),
        "applyAsInt".into(),
        "(I)I".into(),
        "TestLambda".into(),
        "lambda$0".into(),
        "(I)I".into(),
        true,
        Vec::new(),
    );

    let blk = JirBlock::new(
        BlockId(0),
        0x1000,
        vec![
            JirStmt::Assign {
                dst: LocalId(1),
                expr: JirExpr::InvokeDynamicLambda {
                    info: lambda_info,
                    captured_args: Vec::new(),
                },
            },
            JirStmt::Assign {
                dst: LocalId(2),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(1)),
                    java_type: JavaType::Int,
                },
            },
        ],
        JirTerminator::Return(Some(JirExpr::Local(LocalId(2), JavaType::Int))),
    );

    let method = JirMethod::new(
        "run".into(),
        sig,
        0x0009,
        0x1000,
        locals,
        vec![blk],
        Vec::new(),
        false,
    );
    let field = FieldSpec::new(
        "s_prim_0x10".into(),
        JavaType::Int,
        true,
        0x0009,
        0x10,
        Some(StaticInitValue::Int(42)),
    );
    let cls = JirClass::new(
        "TestLambda".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("TestLambda.java".into()),
        0x0021,
        vec![field],
        vec![method],
    );

    let emitted = ClassEmitter::emit_class(&cls, 69).unwrap();
    let (major, method_count) =
        StaticClassVerifier::verify_one(emitted.get_internal_name(), emitted.get_bytes()).unwrap();
    assert_eq!(major, 69);
    assert_eq!(method_count, 3);
}

#[test]
fn emit_and_verify_fp_exception_and_hydrated_collections() {
    let sig = MethodSignature::new(vec![JavaType::Double, JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "d".into(), JavaType::Double, true),
        JirLocal::new(LocalId(1), "div".into(), JavaType::Int, true),
        JirLocal::new(LocalId(2), "scaled".into(), JavaType::Double, false),
        JirLocal::new(LocalId(3), "res".into(), JavaType::Int, false),
        JirLocal::new(
            LocalId(4),
            "ex".into(),
            JavaType::Object("java/lang/Throwable".into()),
            false,
        ),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x2000,
        vec![
            JirStmt::Assign {
                dst: LocalId(2),
                expr: JirExpr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Double)),
                    rhs: Box::new(JirExpr::ConstDouble(10.0)),
                    java_type: JavaType::Double,
                },
            },
            JirStmt::Assign {
                dst: LocalId(3),
                expr: JirExpr::Binary {
                    op: BinaryOp::Div,
                    lhs: Box::new(JirExpr::Unary {
                        op: UnaryOp::D2I,
                        operand: Box::new(JirExpr::Local(LocalId(2), JavaType::Double)),
                        java_type: JavaType::Int,
                    }),
                    rhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                    java_type: JavaType::Int,
                },
            },
        ],
        JirTerminator::Return(Some(JirExpr::Local(LocalId(3), JavaType::Int))),
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x2020,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::ConstInt(-999))),
    )
    .with_exception_catch(Some(LocalId(4)));

    let handlers = vec![JirExceptionHandler::new(
        BlockId(0),
        BlockId(1),
        Some("java/lang/ArithmeticException".into()),
    )];

    let method = JirMethod::new(
        "safeDiv".into(),
        sig,
        0x0009,
        0x2000,
        locals,
        vec![b0, b1],
        handlers,
        false,
    );

    let map_field = FieldSpec::new(
        "h_map".into(),
        JavaType::Object("java/util/HashMap".into()),
        true,
        0x0009,
        0x100,
        Some(StaticInitValue::Hydrated(HeapGraphValue::HashMap {
            entries: vec![(
                HeapGraphValue::String("alpha".into()),
                HeapGraphValue::BoxedInt(17),
            )],
        })),
    );
    let list_field = FieldSpec::new(
        "h_list".into(),
        JavaType::Object("java/util/ArrayList".into()),
        true,
        0x0009,
        0x104,
        Some(StaticInitValue::Hydrated(HeapGraphValue::ArrayList {
            elements: vec![HeapGraphValue::String("fast".into())],
        })),
    );

    let cls = JirClass::new(
        "TestM2".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("TestM2.java".into()),
        0x0021,
        vec![map_field, list_field],
        vec![method],
    );

    let emitted = ClassEmitter::emit_class(&cls, 65).unwrap();
    let (major, method_count) =
        StaticClassVerifier::verify_one(emitted.get_internal_name(), emitted.get_bytes()).unwrap();
    assert_eq!(major, 65);
    assert_eq!(method_count, 3);
}

#[test]
fn emit_and_verify_tableswitch_and_lookupswitch() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![JirLocal::new(LocalId(0), "k".into(), JavaType::Int, true)];

    let m_table = JirMethod::new(
        "tbl".into(),
        sig.clone(),
        0x0009,
        0x3000,
        locals.clone(),
        vec![
            JirBlock::new(
                BlockId(0),
                0x3000,
                Vec::new(),
                JirTerminator::TableSwitch {
                    index: JirExpr::Local(LocalId(0), JavaType::Int),
                    low: 1,
                    high: 3,
                    targets: vec![BlockId(1), BlockId(2), BlockId(3)],
                    default_target: BlockId(4),
                },
            ),
            JirBlock::new(
                BlockId(1),
                0x3010,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(11))),
            ),
            JirBlock::new(
                BlockId(2),
                0x3020,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(22))),
            ),
            JirBlock::new(
                BlockId(3),
                0x3030,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(33))),
            ),
            JirBlock::new(
                BlockId(4),
                0x3040,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(-1))),
            ),
        ],
        Vec::new(),
        false,
    );

    let m_lookup = JirMethod::new(
        "lkp".into(),
        sig,
        0x0009,
        0x3100,
        locals,
        vec![
            JirBlock::new(
                BlockId(0),
                0x3100,
                Vec::new(),
                JirTerminator::LookupSwitch {
                    key: JirExpr::Local(LocalId(0), JavaType::Int),
                    cases: vec![(100, BlockId(1)), (10, BlockId(2)), (5000, BlockId(3))],
                    default_target: BlockId(4),
                },
            ),
            JirBlock::new(
                BlockId(1),
                0x3110,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(101))),
            ),
            JirBlock::new(
                BlockId(2),
                0x3120,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(11))),
            ),
            JirBlock::new(
                BlockId(3),
                0x3130,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(5001))),
            ),
            JirBlock::new(
                BlockId(4),
                0x3140,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(0))),
            ),
        ],
        Vec::new(),
        false,
    );

    let cls = JirClass::new(
        "TestSwitch".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("TestSwitch.java".into()),
        0x0021,
        Vec::new(),
        vec![m_table, m_lookup],
    );

    let emitted = ClassEmitter::emit_class(&cls, 65).unwrap();
    let (major, method_count) =
        StaticClassVerifier::verify_one(emitted.get_internal_name(), emitted.get_bytes()).unwrap();
    assert_eq!(major, 65);
    assert_eq!(method_count, 3);
}

#[test]
fn emit_and_verify_long_double_blobs_and_coalesced_exceptions() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "x".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "a".into(), JavaType::Int, false),
        JirLocal::new(
            LocalId(2),
            "ex".into(),
            JavaType::Object("java/lang/Throwable".into()),
            false,
        ),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x7000,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Div,
                lhs: Box::new(JirExpr::ConstInt(100)),
                rhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::Goto(BlockId(1)),
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x7010,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(1)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::Goto(BlockId(2)),
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x7020,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Mul,
                lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(2)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::Return(Some(JirExpr::Local(LocalId(1), JavaType::Int))),
    );
    let bh = JirBlock::new(
        BlockId(3),
        0x7030,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::ConstInt(-1))),
    )
    .with_exception_catch(Some(LocalId(2)));

    let handlers = vec![
        JirExceptionHandler::new(BlockId(0), BlockId(3), None),
        JirExceptionHandler::new(BlockId(1), BlockId(3), None),
        JirExceptionHandler::new(BlockId(2), BlockId(3), None),
    ];

    let m = JirMethod::new(
        "coalescedTry".into(),
        sig,
        0x0009,
        0x7000,
        locals,
        vec![b0, b1, b2, bh],
        handlers,
        true,
    );

    let f_long = FieldSpec::new(
        "h_longs".into(),
        JavaType::Array(Box::new(JavaType::Long)),
        true,
        0x0009,
        0x200,
        Some(StaticInitValue::HeapBlob {
            resource_name: "META-INF/g2b/longs.bin".into(),
            elem_type: JavaType::Long,
        }),
    );
    let f_dbl = FieldSpec::new(
        "h_dbls".into(),
        JavaType::Array(Box::new(JavaType::Double)),
        true,
        0x0009,
        0x208,
        Some(StaticInitValue::HeapBlob {
            resource_name: "META-INF/g2b/dbls.bin".into(),
            elem_type: JavaType::Double,
        }),
    );

    let cls = JirClass::new(
        "TestOptEmitter".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("TestOptEmitter.java".into()),
        0x0021,
        vec![f_long, f_dbl],
        vec![m],
    );

    let emitted = ClassEmitter::emit_class(&cls, 65).unwrap();
    let (major, method_count) =
        StaticClassVerifier::verify_one(emitted.get_internal_name(), emitted.get_bytes()).unwrap();
    assert_eq!(major, 65);
    assert_eq!(method_count, 3);
}

#[test]
fn emit_and_verify_oversized_64kb_method_outlining() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "x".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "acc".into(), JavaType::Int, false),
    ];

    let mut stmts = vec![JirStmt::Assign {
        dst: LocalId(1),
        expr: JirExpr::Local(LocalId(0), JavaType::Int),
    }];
    for i in 1..8500 {
        stmts.push(JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Xor,
                lhs: Box::new(JirExpr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(31 + (i % 97))),
                    java_type: JavaType::Int,
                }),
                rhs: Box::new(JirExpr::ConstInt(100_000 + i)),
                java_type: JavaType::Int,
            },
        });
    }

    let huge = JirMethod::new(
        "hugeCalc".into(),
        sig,
        0x0009,
        0x8000,
        locals,
        vec![JirBlock::new(
            BlockId(0),
            0x8000,
            stmts,
            JirTerminator::Return(Some(JirExpr::Local(LocalId(1), JavaType::Int))),
        )],
        Vec::new(),
        false,
    );

    let cls = JirClass::new(
        "TestHugeOutline".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("TestHugeOutline.java".into()),
        0x0021,
        Vec::new(),
        vec![huge],
    );

    let emitted = ClassEmitter::emit_class(&cls, 65).unwrap();
    let (major, method_count) =
        StaticClassVerifier::verify_one(emitted.get_internal_name(), emitted.get_bytes()).unwrap();
    assert_eq!(major, 65);
    assert!(method_count >= 3);
    assert!(
        !emitted
            .get_bytes()
            .windows(b"exceeds 64KB".len())
            .any(|w| w == b"exceeds 64KB")
    );
}

#[test]
fn emit_omits_redundant_entry_zero_init_for_definitely_assigned_locals() {
    let obj_ty = JavaType::Object("java/lang/Object".into());
    let str_ty = JavaType::Object("java/lang/String".into());
    let sig = MethodSignature::new(vec![obj_ty.clone()], str_ty.clone(), true);
    let locals = vec![
        JirLocal::new(LocalId(0), "x".into(), obj_ty.clone(), true),
        JirLocal::new(LocalId(1), "v1".into(), str_ty.clone(), false),
        JirLocal::new(LocalId(2), "v2".into(), str_ty.clone(), false),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x9000,
        Vec::new(),
        JirTerminator::CondBranch {
            lhs: JirExpr::InstanceOf {
                expr: Box::new(JirExpr::Local(LocalId(0), obj_ty.clone())),
                class_name: "java/lang/String".into(),
            },
            rhs: JirExpr::ConstInt(1),
            cmp: JirCmp::Eq,
            true_target: BlockId(1),
            false_target: BlockId(2),
        },
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x9010,
        vec![
            JirStmt::Assign {
                dst: LocalId(1),
                expr: JirExpr::CheckCast {
                    expr: Box::new(JirExpr::Local(LocalId(0), obj_ty)),
                    class_name: "java/lang/String".into(),
                    java_type: str_ty.clone(),
                },
            },
            JirStmt::Assign {
                dst: LocalId(2),
                expr: JirExpr::Local(LocalId(1), str_ty.clone()),
            },
        ],
        JirTerminator::Goto(BlockId(3)),
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x9020,
        vec![JirStmt::Assign {
            dst: LocalId(2),
            expr: JirExpr::ConstString("fallback".into()),
        }],
        JirTerminator::Goto(BlockId(3)),
    );
    let b3 = JirBlock::new(
        BlockId(3),
        0x9030,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(2), str_ty))),
    );

    let m = JirMethod::new(
        "cleanEntry".into(),
        sig,
        0x0009,
        0x9000,
        locals,
        vec![b0, b1, b2, b3],
        Vec::new(),
        false,
    );
    let cls = JirClass::new(
        "TestCleanEntry".into(),
        "java/lang/Object".into(),
        Vec::new(),
        Some("TestCleanEntry.java".into()),
        0x0021,
        Vec::new(),
        vec![m],
    );

    let emitted = ClassEmitter::emit_class(&cls, 65).unwrap();
    let (major, _) =
        StaticClassVerifier::verify_one(emitted.get_internal_name(), emitted.get_bytes()).unwrap();
    assert_eq!(major, 65);
    assert!(
        !emitted
            .get_bytes()
            .windows(4)
            .any(|w| w == [0x01, 0x4c, 0x01, 0x4d]),
        "definitely-assigned multi-block locals must not emit entry aconst_null/astore prologue"
    );
}
