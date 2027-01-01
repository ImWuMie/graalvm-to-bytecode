use std::collections::HashSet;

use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    BinaryOp, InvokeKind, JavaType, JirBlock, JirCmp, JirExceptionHandler, JirExpr, JirLocal,
    JirMethod, JirOptimizePass, JirStmt, JirTerminator, MethodOutliner, MethodSignature,
    StackifyPass, UnaryOp,
};

#[test]
fn test_magic_signed_div_and_rem_recovery() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "x".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "lx".into(), JavaType::Long, false),
        JirLocal::new(LocalId(2), "prod".into(), JavaType::Long, false),
        JirLocal::new(LocalId(3), "hi".into(), JavaType::Long, false),
        JirLocal::new(LocalId(4), "q0".into(), JavaType::Int, false),
        JirLocal::new(LocalId(5), "sgn".into(), JavaType::Int, false),
        JirLocal::new(LocalId(6), "q".into(), JavaType::Int, false),
        JirLocal::new(LocalId(7), "rem".into(), JavaType::Int, false),
    ];

    let blk = JirBlock::new(
        BlockId(0),
        0x1000,
        vec![
            JirStmt::Assign {
                dst: LocalId(1),
                expr: JirExpr::Unary {
                    op: UnaryOp::I2L,
                    operand: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                    java_type: JavaType::Long,
                },
            },
            JirStmt::Assign {
                dst: LocalId(2),
                expr: JirExpr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Long)),
                    rhs: Box::new(JirExpr::ConstLong(0x4EC4_EC4Fi64)),
                    java_type: JavaType::Long,
                },
            },
            JirStmt::Assign {
                dst: LocalId(3),
                expr: JirExpr::Binary {
                    op: BinaryOp::Shr,
                    lhs: Box::new(JirExpr::Local(LocalId(2), JavaType::Long)),
                    rhs: Box::new(JirExpr::ConstInt(34)),
                    java_type: JavaType::Long,
                },
            },
            JirStmt::Assign {
                dst: LocalId(4),
                expr: JirExpr::Unary {
                    op: UnaryOp::L2I,
                    operand: Box::new(JirExpr::Local(LocalId(3), JavaType::Long)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(5),
                expr: JirExpr::Binary {
                    op: BinaryOp::UShr,
                    lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(31)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(6),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::Local(LocalId(4), JavaType::Int)),
                    rhs: Box::new(JirExpr::Local(LocalId(5), JavaType::Int)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(7),
                expr: JirExpr::Binary {
                    op: BinaryOp::Sub,
                    lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                    rhs: Box::new(JirExpr::Binary {
                        op: BinaryOp::Mul,
                        lhs: Box::new(JirExpr::Local(LocalId(6), JavaType::Int)),
                        rhs: Box::new(JirExpr::ConstInt(13)),
                        java_type: JavaType::Int,
                    }),
                    java_type: JavaType::Int,
                },
            },
        ],
        JirTerminator::Return(Some(JirExpr::Local(LocalId(7), JavaType::Int))),
    );

    let mut m = JirMethod::new(
        "mod13".into(),
        sig,
        0x0009,
        0x1000,
        locals,
        vec![blk],
        Vec::new(),
        false,
    );

    let opt_stats = JirOptimizePass::optimize_method(&mut m, &HashSet::new());
    assert!(opt_stats.get_magic_divs_recovered() >= 2);

    let stack_stats = StackifyPass::stackify_method(&mut m);
    assert!(stack_stats.get_locals_after() <= 2);

    let ret_expr = match m.get_blocks()[0].get_terminator() {
        JirTerminator::Return(Some(e)) => e,
        other => panic!("expected Return(Some), got {other:?}"),
    };
    assert!(matches!(
        ret_expr,
        JirExpr::Binary {
            op: BinaryOp::Rem,
            rhs,
            ..
        } if matches!(rhs.as_ref(), JirExpr::ConstInt(13))
    ));
}

#[test]
fn test_algebraic_shift_add_and_select_reductions() {
    let sig = MethodSignature::new(vec![JavaType::Int, JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "a".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "b".into(), JavaType::Int, true),
        JirLocal::new(LocalId(2), "t1".into(), JavaType::Int, false),
        JirLocal::new(LocalId(3), "t2".into(), JavaType::Int, false),
        JirLocal::new(LocalId(4), "mn".into(), JavaType::Int, false),
        JirLocal::new(LocalId(5), "flag".into(), JavaType::Int, false),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x2000,
        vec![
            JirStmt::Assign {
                dst: LocalId(2),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::Binary {
                        op: BinaryOp::Shl,
                        lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                        rhs: Box::new(JirExpr::ConstInt(3)),
                        java_type: JavaType::Int,
                    }),
                    rhs: Box::new(JirExpr::Binary {
                        op: BinaryOp::Shl,
                        lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                        rhs: Box::new(JirExpr::ConstInt(1)),
                        java_type: JavaType::Int,
                    }),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(3),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::Local(LocalId(2), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(0)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(4),
                expr: JirExpr::Select {
                    lhs: Box::new(JirExpr::Local(LocalId(3), JavaType::Int)),
                    rhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                    cmp: JirCmp::Lt,
                    true_val: Box::new(JirExpr::Local(LocalId(3), JavaType::Int)),
                    false_val: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(5),
                expr: JirExpr::Select {
                    lhs: Box::new(JirExpr::Local(LocalId(4), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(100)),
                    cmp: JirCmp::Gt,
                    true_val: Box::new(JirExpr::ConstInt(1)),
                    false_val: Box::new(JirExpr::ConstInt(0)),
                    java_type: JavaType::Int,
                },
            },
        ],
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(5), JavaType::Int),
            rhs: JirExpr::ConstInt(0),
            cmp: JirCmp::Ne,
            true_target: BlockId(1),
            false_target: BlockId(2),
        },
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x2010,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::ConstInt(100))),
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x2020,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(4), JavaType::Int))),
    );

    let mut m = JirMethod::new(
        "clamp".into(),
        sig,
        0x0009,
        0x2000,
        locals,
        vec![b0, b1, b2],
        Vec::new(),
        false,
    );

    let stats = JirOptimizePass::optimize_method(&mut m, &HashSet::new());
    assert!(stats.get_algebraic_folds() >= 2);
    assert!(stats.get_selects_reduced() >= 2);

    let has_math_min = m.get_blocks()[0].get_stmts().iter().any(|s| {
        matches!(
            s,
            JirStmt::Invoke {
                kind: InvokeKind::Static,
                owner,
                name,
                ..
            } if owner == "java/lang/Math" && name == "min"
        )
    });
    assert!(has_math_min);

    assert!(matches!(
        m.get_blocks()[0].get_terminator(),
        JirTerminator::CondBranch {
            cmp: JirCmp::Gt,
            rhs: JirExpr::ConstInt(100),
            ..
        }
    ));
}

#[test]
fn test_stackify_preserves_select_and_eh_liveness_and_compacts_slots() {
    let sig = MethodSignature::new(vec![JavaType::Int, JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "a".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "b".into(), JavaType::Int, true),
        JirLocal::new(LocalId(2), "t0".into(), JavaType::Int, false),
        JirLocal::new(LocalId(3), "t1".into(), JavaType::Int, false),
        JirLocal::new(LocalId(4), "dead".into(), JavaType::Int, false),
        JirLocal::new(LocalId(5), "sel".into(), JavaType::Int, false),
        JirLocal::new(LocalId(6), "eh_saved".into(), JavaType::Int, false),
        JirLocal::new(LocalId(7), "res".into(), JavaType::Int, false),
        JirLocal::new(
            LocalId(8),
            "ex".into(),
            JavaType::Object("java/lang/Throwable".into()),
            false,
        ),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x3000,
        vec![
            JirStmt::Assign {
                dst: LocalId(6),
                expr: JirExpr::ConstInt(77),
            },
            JirStmt::Assign {
                dst: LocalId(2),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                    rhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(4),
                expr: JirExpr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(99)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(3),
                expr: JirExpr::Binary {
                    op: BinaryOp::Div,
                    lhs: Box::new(JirExpr::Local(LocalId(2), JavaType::Int)),
                    rhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(5),
                expr: JirExpr::Select {
                    lhs: Box::new(JirExpr::Local(LocalId(3), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(0)),
                    cmp: JirCmp::Gt,
                    true_val: Box::new(JirExpr::ConstInt(10)),
                    false_val: Box::new(JirExpr::ConstInt(20)),
                    java_type: JavaType::Int,
                },
            },
            JirStmt::Assign {
                dst: LocalId(7),
                expr: JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(JirExpr::Local(LocalId(5), JavaType::Int)),
                    rhs: Box::new(JirExpr::ConstInt(1)),
                    java_type: JavaType::Int,
                },
            },
        ],
        JirTerminator::Return(Some(JirExpr::Local(LocalId(7), JavaType::Int))),
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x3020,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(6), JavaType::Int))),
    )
    .with_exception_catch(Some(LocalId(8)));

    let mut m = JirMethod::new(
        "guarded".into(),
        sig,
        0x0009,
        0x3000,
        locals,
        vec![b0, b1],
        vec![JirExceptionHandler::new(BlockId(0), BlockId(1), None)],
        false,
    );

    let stats = StackifyPass::stackify_method(&mut m);
    assert!(stats.get_dead_stores_removed() >= 1);
    assert!(stats.get_exprs_inlined() >= 1);
    assert!(stats.get_locals_after() < stats.get_locals_before());

    let has_top_level_select = m.get_blocks()[0].get_stmts().iter().any(|s| {
        matches!(
            s,
            JirStmt::Assign {
                expr: JirExpr::Select { .. },
                ..
            }
        )
    });
    assert!(has_top_level_select);

    let has_eh_store = m.get_blocks()[0].get_stmts().iter().any(|s| {
        matches!(
            s,
            JirStmt::Assign {
                expr: JirExpr::ConstInt(77),
                ..
            }
        )
    });
    assert!(has_eh_store);
}

#[test]
fn test_idioms_new_instance_and_cast_elision() {
    // This test only needs a known constructor. Version-dependent JDK
    // constructor pairing is exercised separately with a synthetic ct.sym.
    const BUILDER: &str = "demo/Builder";
    let sig = MethodSignature::new(
        vec![JavaType::Array(Box::new(JavaType::Int))],
        JavaType::Object("java/lang/String".into()),
        true,
    );
    let locals = vec![
        JirLocal::new(
            LocalId(0),
            "src".into(),
            JavaType::Array(Box::new(JavaType::Int)),
            true,
        ),
        JirLocal::new(
            LocalId(1),
            "arr".into(),
            JavaType::Array(Box::new(JavaType::Int)),
            false,
        ),
        JirLocal::new(
            LocalId(2),
            "sb".into(),
            JavaType::Object("java/lang/Object".into()),
            false,
        ),
        JirLocal::new(
            LocalId(3),
            "str_obj".into(),
            JavaType::Object("java/lang/Object".into()),
            false,
        ),
        JirLocal::new(
            LocalId(4),
            "out".into(),
            JavaType::Object("java/lang/String".into()),
            false,
        ),
    ];

    let mut stmts = vec![
        JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::NewArray {
                elem_type: JavaType::Int,
                length: Box::new(JirExpr::ConstInt(16)),
            },
        },
        JirStmt::StoreArray {
            array: JirExpr::Local(LocalId(1), JavaType::Array(Box::new(JavaType::Int))),
            index: JirExpr::ConstInt(0),
            elem_type: JavaType::Int,
            value: JirExpr::ConstInt(0),
        },
    ];
    for i in 1..7 {
        stmts.push(JirStmt::StoreArray {
            array: JirExpr::Local(LocalId(1), JavaType::Array(Box::new(JavaType::Int))),
            index: JirExpr::ConstInt(i),
            elem_type: JavaType::Int,
            value: JirExpr::ConstInt(42),
        });
    }
    for i in 0..4 {
        stmts.push(JirStmt::StoreArray {
            array: JirExpr::Local(LocalId(1), JavaType::Array(Box::new(JavaType::Int))),
            index: JirExpr::ConstInt(8 + i),
            elem_type: JavaType::Int,
            value: JirExpr::LoadArray {
                array: Box::new(JirExpr::Local(
                    LocalId(0),
                    JavaType::Array(Box::new(JavaType::Int)),
                )),
                index: Box::new(JirExpr::ConstInt(i)),
                elem_type: JavaType::Int,
            },
        });
    }
    stmts.push(JirStmt::Assign {
        dst: LocalId(2),
        expr: JirExpr::NewObject(BUILDER.into()),
    });
    stmts.push(JirStmt::Invoke {
        dst: None,
        kind: InvokeKind::Special,
        owner: BUILDER.into(),
        name: "<init>".into(),
        desc: "(I)V".into(),
        args: vec![
            JirExpr::Local(LocalId(2), JavaType::Object(BUILDER.into())),
            JirExpr::ConstInt(32),
        ],
        return_type: JavaType::Void,
    });
    stmts.push(JirStmt::Assign {
        dst: LocalId(3),
        expr: JirExpr::ConstString("hello".into()),
    });
    stmts.push(JirStmt::Assign {
        dst: LocalId(4),
        expr: JirExpr::CheckCast {
            expr: Box::new(JirExpr::Local(
                LocalId(3),
                JavaType::Object("java/lang/Object".into()),
            )),
            class_name: "java/lang/String".into(),
            java_type: JavaType::Object("java/lang/String".into()),
        },
    });

    let blk = JirBlock::new(
        BlockId(0),
        0x4000,
        stmts,
        JirTerminator::Return(Some(JirExpr::Local(
            LocalId(4),
            JavaType::Object("java/lang/String".into()),
        ))),
    );

    let mut m = JirMethod::new(
        "idioms".into(),
        sig,
        0x0009,
        0x4000,
        locals,
        vec![blk],
        Vec::new(),
        false,
    );

    let stats = JirOptimizePass::optimize_method(&mut m, &HashSet::from([BUILDER.into()]));
    assert!(stats.get_idioms_folded() >= 3);
    assert_eq!(stats.get_ctors_paired(), 1);
    assert!(stats.get_locals_refined() >= 1);
    assert!(stats.get_casts_elided() >= 1);

    let stmts_out = m.get_blocks()[0].get_stmts();
    assert!(stmts_out.iter().any(|s| matches!(
        s,
        JirStmt::Invoke {
            owner,
            name,
            ..
        } if owner == "java/util/Arrays" && name == "fill"
    )));
    assert!(stmts_out.iter().any(|s| matches!(
        s,
        JirStmt::Invoke {
            owner,
            name,
            ..
        } if owner == "java/lang/System" && name == "arraycopy"
    )));
    assert!(stmts_out.iter().any(|s| matches!(
        s,
        JirStmt::NewInstance { class_name, .. } if class_name == BUILDER
    )));
}

#[test]
fn test_method_outliner_subgraph_and_giant_block() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "x".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "acc".into(), JavaType::Int, false),
    ];

    let mut stmts = vec![JirStmt::Assign {
        dst: LocalId(1),
        expr: JirExpr::Local(LocalId(0), JavaType::Int),
    }];
    for i in 1..60 {
        stmts.push(JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(i)),
                java_type: JavaType::Int,
            },
        });
    }
    let big_m = JirMethod::new(
        "giant".into(),
        sig.clone(),
        0x0009,
        0x5000,
        locals.clone(),
        vec![JirBlock::new(
            BlockId(0),
            0x5000,
            stmts,
            JirTerminator::Return(Some(JirExpr::Local(LocalId(1), JavaType::Int))),
        )],
        Vec::new(),
        false,
    );

    let mut counter = 0usize;
    let (reduced, helper) =
        MethodOutliner::split_once("Demo", false, &big_m, &mut counter).unwrap();
    assert_eq!(counter, 1);
    assert_eq!(helper.get_name(), "__g2b_outline_0");
    assert!(reduced.get_blocks()[0].get_stmts().len() < big_m.get_blocks()[0].get_stmts().len());
    assert!(helper.get_blocks()[0].get_stmts().len() < big_m.get_blocks()[0].get_stmts().len());

    let b0 = JirBlock::new(
        BlockId(0),
        0x6000,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Local(LocalId(0), JavaType::Int),
        }],
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(0), JavaType::Int),
            rhs: JirExpr::ConstInt(0),
            cmp: JirCmp::Gt,
            true_target: BlockId(1),
            false_target: BlockId(4),
        },
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x6010,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Mul,
                lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(3)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(1), JavaType::Int),
            rhs: JirExpr::ConstInt(10),
            cmp: JirCmp::Lt,
            true_target: BlockId(2),
            false_target: BlockId(3),
        },
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x6020,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(5)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::Goto(BlockId(4)),
    );
    let b3 = JirBlock::new(
        BlockId(3),
        0x6030,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Sub,
                lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(2)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::Goto(BlockId(4)),
    );
    let b4 = JirBlock::new(
        BlockId(4),
        0x6040,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(1), JavaType::Int))),
    );
    let cfg_m = JirMethod::new(
        "sese".into(),
        sig,
        0x0009,
        0x6000,
        locals,
        vec![b0, b1, b2, b3, b4],
        Vec::new(),
        false,
    );

    let (reduced_cfg, helper_cfg) =
        MethodOutliner::split_once("Demo", false, &cfg_m, &mut counter).unwrap();
    assert_eq!(counter, 2);
    assert_eq!(helper_cfg.get_name(), "__g2b_outline_1");
    assert!(reduced_cfg.get_blocks().len() < cfg_m.get_blocks().len());
    assert!(reduced_cfg.get_blocks().iter().any(|b| {
        b.get_stmts()
            .iter()
            .any(|s| matches!(s, JirStmt::Invoke { name, .. } if name == "__g2b_outline_1"))
    }));
}

#[test]
fn test_stackify_global_cross_block_copy_propagation_eliminates_this_spill() {
    let owner_ty = JavaType::Object("demo/Widget".into());
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Void, false);
    let locals = vec![
        JirLocal::new(LocalId(0), "this".into(), owner_ty.clone(), true),
        JirLocal::new(LocalId(1), "flag".into(), JavaType::Int, true),
        JirLocal::new(LocalId(2), "this_copy".into(), owner_ty.clone(), false),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x7000,
        vec![JirStmt::Assign {
            dst: LocalId(2),
            expr: JirExpr::Local(LocalId(0), owner_ty.clone()),
        }],
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(1), JavaType::Int),
            rhs: JirExpr::ConstInt(0),
            cmp: JirCmp::Eq,
            true_target: BlockId(2),
            false_target: BlockId(1),
        },
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x7010,
        vec![
            JirStmt::Assign {
                dst: LocalId(0),
                expr: JirExpr::Local(LocalId(2), owner_ty.clone()),
            },
            JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Virtual,
                owner: "demo/Widget".into(),
                name: "repaint".into(),
                desc: "()V".into(),
                args: vec![JirExpr::Local(LocalId(2), owner_ty.clone())],
                return_type: JavaType::Void,
            },
        ],
        JirTerminator::Goto(BlockId(2)),
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x7020,
        vec![JirStmt::Invoke {
            dst: None,
            kind: InvokeKind::Virtual,
            owner: "demo/Widget".into(),
            name: "flush".into(),
            desc: "()V".into(),
            args: vec![JirExpr::Local(LocalId(2), owner_ty)],
            return_type: JavaType::Void,
        }],
        JirTerminator::Return(None),
    );

    let mut m = JirMethod::new(
        "update".into(),
        sig,
        0x0001,
        0x7000,
        locals,
        vec![b0, b1, b2],
        Vec::new(),
        false,
    );

    StackifyPass::stackify_method(&mut m);
    assert_eq!(m.get_locals().len(), 2);
    assert!(m.get_blocks()[0].get_stmts().is_empty());
}

#[test]
fn test_stackify_coalesces_new_instance_immediate_copy() {
    let lhm_ty = JavaType::Object("java/util/LinkedHashMap".into());
    let obj_ty = JavaType::Object("java/lang/Object".into());
    let sig = MethodSignature::new(Vec::new(), obj_ty.clone(), true);
    let locals = vec![
        JirLocal::new(LocalId(0), "tmp".into(), lhm_ty.clone(), false),
        JirLocal::new(LocalId(1), "out".into(), obj_ty.clone(), false),
    ];
    let b0 = JirBlock::new(
        BlockId(0),
        0x8000,
        vec![
            JirStmt::NewInstance {
                dst: Some(LocalId(0)),
                class_name: "java/util/LinkedHashMap".into(),
                desc: "()V".into(),
                args: Vec::new(),
            },
            JirStmt::Assign {
                dst: LocalId(1),
                expr: JirExpr::Local(LocalId(0), lhm_ty),
            },
        ],
        JirTerminator::Return(Some(JirExpr::Local(LocalId(1), obj_ty))),
    );
    let mut m = JirMethod::new(
        "makeMap".into(),
        sig,
        0x0009,
        0x8000,
        locals,
        vec![b0],
        Vec::new(),
        false,
    );

    StackifyPass::stackify_method(&mut m);
    assert_eq!(m.get_blocks()[0].get_stmts().len(), 1);
    assert_eq!(m.get_locals().len(), 1);
}
