use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    BinaryOp, CfgSimplifyPass, InvokeKind, JavaType, JirBlock, JirCmp, JirExceptionHandler,
    JirExpr, JirLocal, JirMethod, JirStmt, JirTerminator, MethodSignature,
};

#[test]
fn threads_empty_blocks_merges_single_pred_and_folds_return_trampoline() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "p0".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "r".into(), JavaType::Int, false),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x100,
        Vec::new(),
        JirTerminator::Goto(BlockId(1)),
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x104,
        Vec::new(),
        JirTerminator::Goto(BlockId(2)),
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x108,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(JirExpr::Local(LocalId(0), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(7)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::Goto(BlockId(3)),
    );
    let b3 = JirBlock::new(
        BlockId(3),
        0x110,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(1), JavaType::Int))),
    );

    let mut method = JirMethod::new(
        "calc".into(),
        sig,
        0x0009,
        0x100,
        locals,
        vec![b0, b1, b2, b3],
        Vec::new(),
        false,
    );

    let stats = CfgSimplifyPass::simplify_method(&mut method);
    assert_eq!(stats.get_blocks_before(), 4);
    assert_eq!(stats.get_blocks_after(), 1);
    assert!(matches!(
        method.get_blocks()[0].get_terminator(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(1), _)))
    ));
}

#[test]
fn eliminates_redundant_npe_and_bounds_check_before_array_load() {
    let arr_ty = JavaType::Array(Box::new(JavaType::Int));
    let sig = MethodSignature::new(vec![arr_ty.clone(), JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "arr".into(), arr_ty.clone(), true),
        JirLocal::new(LocalId(1), "idx".into(), JavaType::Int, true),
        JirLocal::new(LocalId(2), "len".into(), JavaType::Int, false),
        JirLocal::new(LocalId(3), "val".into(), JavaType::Int, false),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x200,
        Vec::new(),
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(0), arr_ty.clone()),
            rhs: JirExpr::ConstNull,
            cmp: JirCmp::Eq,
            true_target: BlockId(4),
            false_target: BlockId(1),
        },
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x208,
        vec![JirStmt::Assign {
            dst: LocalId(2),
            expr: JirExpr::ArrayLength(Box::new(JirExpr::Local(LocalId(0), arr_ty.clone()))),
        }],
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(2), JavaType::Int),
            rhs: JirExpr::Local(LocalId(1), JavaType::Int),
            cmp: JirCmp::UnsignedLe,
            true_target: BlockId(5),
            false_target: BlockId(2),
        },
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x210,
        vec![JirStmt::Assign {
            dst: LocalId(3),
            expr: JirExpr::LoadArray {
                array: Box::new(JirExpr::Local(LocalId(0), arr_ty)),
                index: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                elem_type: JavaType::Int,
            },
        }],
        JirTerminator::Goto(BlockId(3)),
    );
    let b3 = JirBlock::new(
        BlockId(3),
        0x218,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(3), JavaType::Int))),
    );
    let b4 = JirBlock::new(
        BlockId(4),
        0x220,
        Vec::new(),
        JirTerminator::ThrowNew {
            exception_class: "java/lang/NullPointerException".into(),
            message: None,
        },
    );
    let b5 = JirBlock::new(
        BlockId(5),
        0x228,
        Vec::new(),
        JirTerminator::ThrowNew {
            exception_class: "java/lang/IndexOutOfBoundsException".into(),
            message: None,
        },
    );

    let mut method = JirMethod::new(
        "getElem".into(),
        sig,
        0x0009,
        0x200,
        locals,
        vec![b0, b1, b2, b3, b4, b5],
        Vec::new(),
        false,
    );

    let stats = CfgSimplifyPass::simplify_method(&mut method);
    assert_eq!(stats.get_redundant_guards_removed(), 2);
    assert_eq!(stats.get_blocks_after(), 1);
}

#[test]
fn recovers_dense_tableswitch_and_sparse_lookupswitch_from_branch_trees() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![JirLocal::new(LocalId(0), "k".into(), JavaType::Int, true)];

    let dense_blocks = vec![
        JirBlock::new(
            BlockId(0),
            0x300,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(2),
                cmp: JirCmp::Lt,
                true_target: BlockId(1),
                false_target: BlockId(2),
            },
        ),
        JirBlock::new(
            BlockId(1),
            0x310,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(0),
                cmp: JirCmp::Eq,
                true_target: BlockId(5),
                false_target: BlockId(3),
            },
        ),
        JirBlock::new(
            BlockId(3),
            0x318,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(1),
                cmp: JirCmp::Eq,
                true_target: BlockId(6),
                false_target: BlockId(9),
            },
        ),
        JirBlock::new(
            BlockId(2),
            0x320,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(2),
                cmp: JirCmp::Eq,
                true_target: BlockId(7),
                false_target: BlockId(4),
            },
        ),
        JirBlock::new(
            BlockId(4),
            0x328,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(3),
                cmp: JirCmp::Eq,
                true_target: BlockId(8),
                false_target: BlockId(9),
            },
        ),
        JirBlock::new(
            BlockId(5),
            0x330,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(10))),
        ),
        JirBlock::new(
            BlockId(6),
            0x338,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(20))),
        ),
        JirBlock::new(
            BlockId(7),
            0x340,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(30))),
        ),
        JirBlock::new(
            BlockId(8),
            0x348,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(40))),
        ),
        JirBlock::new(
            BlockId(9),
            0x350,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(-1))),
        ),
    ];

    let mut dense = JirMethod::new(
        "denseSwitch".into(),
        sig.clone(),
        0x0009,
        0x300,
        locals.clone(),
        dense_blocks,
        Vec::new(),
        false,
    );
    let stats = CfgSimplifyPass::simplify_method(&mut dense);
    assert_eq!(stats.get_switches_recovered(), 1);
    assert_eq!(stats.get_blocks_after(), 6);
    assert!(matches!(
        dense.get_blocks()[0].get_terminator(),
        JirTerminator::TableSwitch { low: 0, high: 3, targets, .. } if targets.len() == 4
    ));

    let sparse_blocks = vec![
        JirBlock::new(
            BlockId(0),
            0x400,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(10),
                cmp: JirCmp::Eq,
                true_target: BlockId(3),
                false_target: BlockId(1),
            },
        ),
        JirBlock::new(
            BlockId(1),
            0x408,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(500),
                cmp: JirCmp::Eq,
                true_target: BlockId(4),
                false_target: BlockId(2),
            },
        ),
        JirBlock::new(
            BlockId(2),
            0x410,
            Vec::new(),
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), JavaType::Int),
                rhs: JirExpr::ConstInt(9000),
                cmp: JirCmp::Eq,
                true_target: BlockId(5),
                false_target: BlockId(6),
            },
        ),
        JirBlock::new(
            BlockId(3),
            0x420,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(1))),
        ),
        JirBlock::new(
            BlockId(4),
            0x428,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(2))),
        ),
        JirBlock::new(
            BlockId(5),
            0x430,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(3))),
        ),
        JirBlock::new(
            BlockId(6),
            0x438,
            Vec::new(),
            JirTerminator::Return(Some(JirExpr::ConstInt(0))),
        ),
    ];

    let mut sparse = JirMethod::new(
        "sparseSwitch".into(),
        sig,
        0x0009,
        0x400,
        locals,
        sparse_blocks,
        Vec::new(),
        false,
    );
    let stats2 = CfgSimplifyPass::simplify_method(&mut sparse);
    assert_eq!(stats2.get_switches_recovered(), 1);
    assert!(matches!(
        sparse.get_blocks()[0].get_terminator(),
        JirTerminator::LookupSwitch { cases, .. } if cases.len() == 3
    ));
}

#[test]
fn detects_natural_loops_and_preserves_try_catch_boundaries() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Int, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "n".into(), JavaType::Int, true),
        JirLocal::new(LocalId(1), "i".into(), JavaType::Int, false),
        JirLocal::new(
            LocalId(2),
            "ex".into(),
            JavaType::Object("java/lang/Throwable".into()),
            false,
        ),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x500,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::ConstInt(0),
        }],
        JirTerminator::Goto(BlockId(1)),
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x508,
        Vec::new(),
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(1), JavaType::Int),
            rhs: JirExpr::Local(LocalId(0), JavaType::Int),
            cmp: JirCmp::Lt,
            true_target: BlockId(2),
            false_target: BlockId(3),
        },
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x510,
        vec![JirStmt::Assign {
            dst: LocalId(1),
            expr: JirExpr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(JirExpr::Local(LocalId(1), JavaType::Int)),
                rhs: Box::new(JirExpr::ConstInt(1)),
                java_type: JavaType::Int,
            },
        }],
        JirTerminator::Goto(BlockId(1)),
    );
    let b3 = JirBlock::new(
        BlockId(3),
        0x520,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::Local(LocalId(1), JavaType::Int))),
    );
    let b4 = JirBlock::new(
        BlockId(4),
        0x530,
        Vec::new(),
        JirTerminator::Return(Some(JirExpr::ConstInt(-1))),
    )
    .with_exception_catch(Some(LocalId(2)));

    let mut method = JirMethod::new(
        "loopWithTry".into(),
        sig,
        0x0009,
        0x500,
        locals,
        vec![b0, b1, b2, b3, b4],
        vec![JirExceptionHandler::new(BlockId(2), BlockId(4), None)],
        false,
    );

    let stats = CfgSimplifyPass::simplify_method(&mut method);
    assert_eq!(stats.get_loops_detected(), 1);
    assert_eq!(method.get_loops().len(), 1);
    assert_eq!(method.get_loops()[0].get_depth(), 1);
    assert_eq!(method.get_exception_handlers().len(), 1);
    assert_ne!(
        method.get_exception_handlers()[0].get_try_block(),
        method.get_exception_handlers()[0].get_handler_block()
    );
}

#[test]
fn recovers_typed_exception_handler_eliminates_try_npe_and_merges_tails() {
    let this_ty = JavaType::Object("demo/Dialog".into());
    let str_ty = JavaType::Object("java/lang/String".into());
    let thr_ty = JavaType::Object("java/lang/Throwable".into());
    let err_ty = JavaType::Object("demo/ParseError".into());
    let sig = MethodSignature::new(vec![str_ty.clone()], JavaType::Void, false);
    let locals = vec![
        JirLocal::new(LocalId(0), "this".into(), this_ty.clone(), true),
        JirLocal::new(LocalId(1), "s".into(), str_ty.clone(), true),
        JirLocal::new(LocalId(2), "ex".into(), thr_ty.clone(), false),
        JirLocal::new(LocalId(3), "pe".into(), err_ty.clone(), false),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x100,
        Vec::new(),
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(1), str_ty.clone()),
            rhs: JirExpr::ConstNull,
            cmp: JirCmp::Eq,
            true_target: BlockId(2),
            false_target: BlockId(1),
        },
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x110,
        vec![JirStmt::Invoke {
            dst: None,
            kind: InvokeKind::Virtual,
            owner: "java/lang/String".into(),
            name: "length".into(),
            desc: "()I".into(),
            args: vec![JirExpr::Local(LocalId(1), str_ty)],
            return_type: JavaType::Int,
        }],
        JirTerminator::Return(None),
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x120,
        vec![JirStmt::Assign {
            dst: LocalId(2),
            expr: JirExpr::NewObject("java/lang/NullPointerException".into()),
        }],
        JirTerminator::Goto(BlockId(3)),
    );
    let b3 = JirBlock::new(
        BlockId(3),
        0x130,
        Vec::new(),
        JirTerminator::CondBranch {
            lhs: JirExpr::InstanceOf {
                expr: Box::new(JirExpr::Local(LocalId(2), thr_ty.clone())),
                class_name: "demo/ParseError".into(),
            },
            rhs: JirExpr::ConstInt(1),
            cmp: JirCmp::Eq,
            true_target: BlockId(4),
            false_target: BlockId(5),
        },
    )
    .with_exception_catch(Some(LocalId(2)));
    let b4 = JirBlock::new(
        BlockId(4),
        0x140,
        vec![JirStmt::Assign {
            dst: LocalId(3),
            expr: JirExpr::CheckCast {
                expr: Box::new(JirExpr::Local(LocalId(2), thr_ty.clone())),
                class_name: "demo/ParseError".into(),
                java_type: err_ty,
            },
        }],
        JirTerminator::Return(None),
    );
    let b5 = JirBlock::new(
        BlockId(5),
        0x150,
        Vec::new(),
        JirTerminator::Rethrow(JirExpr::Local(LocalId(2), thr_ty)),
    );

    let mut method = JirMethod::new(
        "showHelp".into(),
        sig,
        0x0001,
        0x100,
        locals,
        vec![b0, b1, b2, b3, b4, b5],
        vec![JirExceptionHandler::new(BlockId(1), BlockId(3), None)],
        false,
    );

    CfgSimplifyPass::simplify_method(&mut method);
    assert!(method.get_blocks().len() <= 3);
    assert!(method.get_blocks().iter().all(|b| !matches!(
        b.get_terminator(),
        JirTerminator::Rethrow(_) | JirTerminator::CondBranch { .. }
    )));
    assert_eq!(method.get_exception_handlers().len(), 1);
    assert_eq!(
        method.get_exception_handlers()[0].get_catch_type(),
        Some("demo/ParseError")
    );
}

#[test]
fn merges_duplicated_common_tails_across_branches() {
    let sig = MethodSignature::new(vec![JavaType::Int], JavaType::Void, true);
    let locals = vec![
        JirLocal::new(LocalId(0), "mode".into(), JavaType::Int, true),
        JirLocal::new(
            LocalId(1),
            "msg".into(),
            JavaType::Object("java/lang/String".into()),
            false,
        ),
    ];
    let str_ty = JavaType::Object("java/lang/String".into());
    let shared_call = |name: &str| JirStmt::Invoke {
        dst: None,
        kind: InvokeKind::Static,
        owner: "demo/Ui".into(),
        name: name.into(),
        desc: "(Ljava/lang/String;)V".into(),
        args: vec![JirExpr::Local(LocalId(1), str_ty.clone())],
        return_type: JavaType::Void,
    };

    let b0 = JirBlock::new(
        BlockId(0),
        0x200,
        Vec::new(),
        JirTerminator::CondBranch {
            lhs: JirExpr::Local(LocalId(0), JavaType::Int),
            rhs: JirExpr::ConstInt(3),
            cmp: JirCmp::Eq,
            true_target: BlockId(1),
            false_target: BlockId(2),
        },
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x210,
        vec![
            JirStmt::Assign {
                dst: LocalId(1),
                expr: JirExpr::ConstString("A".into()),
            },
            shared_call("step1"),
            shared_call("step2"),
        ],
        JirTerminator::Return(None),
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x220,
        vec![
            JirStmt::Assign {
                dst: LocalId(1),
                expr: JirExpr::ConstString("B".into()),
            },
            shared_call("step1"),
            shared_call("step2"),
        ],
        JirTerminator::Return(None),
    );

    let mut method = JirMethod::new(
        "tailMerge".into(),
        sig,
        0x0009,
        0x200,
        locals,
        vec![b0, b1, b2],
        Vec::new(),
        false,
    );

    CfgSimplifyPass::simplify_method(&mut method);
    let step1_count: usize = method
        .get_blocks()
        .iter()
        .flat_map(|b| b.get_stmts())
        .filter(|s| matches!(s, JirStmt::Invoke { name, .. } if name == "step1"))
        .count();
    assert_eq!(step1_count, 1);
}

#[test]
fn places_merging_catch_inline_before_merge_and_extends_trap_free_try() {
    let obj_ty = JavaType::Object("java/lang/Object".into());
    let str_ty = JavaType::Object("java/lang/String".into());
    let thr_ty = JavaType::Object("java/lang/Throwable".into());
    let sig = MethodSignature::new(vec![obj_ty.clone()], str_ty.clone(), true);
    let locals = vec![
        JirLocal::new(LocalId(0), "bundle".into(), obj_ty.clone(), true),
        JirLocal::new(LocalId(1), "val".into(), obj_ty.clone(), false),
        JirLocal::new(LocalId(2), "res".into(), str_ty.clone(), false),
        JirLocal::new(LocalId(3), "ex".into(), thr_ty, false),
    ];

    let b0 = JirBlock::new(
        BlockId(0),
        0x300,
        vec![JirStmt::Invoke {
            dst: Some(LocalId(1)),
            kind: InvokeKind::Virtual,
            owner: "java/util/ResourceBundle".into(),
            name: "getObject".into(),
            desc: "(Ljava/lang/String;)Ljava/lang/Object;".into(),
            args: vec![
                JirExpr::Local(LocalId(0), obj_ty.clone()),
                JirExpr::ConstString("K".into()),
            ],
            return_type: obj_ty.clone(),
        }],
        JirTerminator::Goto(BlockId(1)),
    );
    let b1 = JirBlock::new(
        BlockId(1),
        0x310,
        Vec::new(),
        JirTerminator::CondBranch {
            lhs: JirExpr::InstanceOf {
                expr: Box::new(JirExpr::Local(LocalId(1), obj_ty.clone())),
                class_name: "java/lang/String".into(),
            },
            rhs: JirExpr::ConstInt(1),
            cmp: JirCmp::Eq,
            true_target: BlockId(2),
            false_target: BlockId(3),
        },
    );
    let b2 = JirBlock::new(
        BlockId(2),
        0x320,
        vec![JirStmt::Assign {
            dst: LocalId(2),
            expr: JirExpr::CheckCast {
                expr: Box::new(JirExpr::Local(LocalId(1), obj_ty)),
                class_name: "java/lang/String".into(),
                java_type: str_ty.clone(),
            },
        }],
        JirTerminator::Goto(BlockId(5)),
    );
    let b3 = JirBlock::new(
        BlockId(3),
        0x330,
        vec![JirStmt::Assign {
            dst: LocalId(2),
            expr: JirExpr::ConstString(String::new()),
        }],
        JirTerminator::Goto(BlockId(5)),
    );
    let b4 = JirBlock::new(
        BlockId(4),
        0x340,
        vec![JirStmt::Assign {
            dst: LocalId(2),
            expr: JirExpr::ConstString(String::new()),
        }],
        JirTerminator::Goto(BlockId(5)),
    )
    .with_exception_catch(Some(LocalId(3)));
    let b5 = JirBlock::new(
        BlockId(5),
        0x350,
        vec![JirStmt::Invoke {
            dst: None,
            kind: InvokeKind::Static,
            owner: "demo/Ui".into(),
            name: "setTooltip".into(),
            desc: "(Ljava/lang/String;)V".into(),
            args: vec![JirExpr::Local(LocalId(2), str_ty.clone())],
            return_type: JavaType::Void,
        }],
        JirTerminator::Return(Some(JirExpr::Local(LocalId(2), str_ty))),
    );

    let mut method = JirMethod::new(
        "inlineCatch".into(),
        sig,
        0x0009,
        0x300,
        locals,
        vec![b0, b1, b2, b3, b4, b5],
        vec![JirExceptionHandler::new(BlockId(0), BlockId(4), None)],
        false,
    );

    CfgSimplifyPass::simplify_method(&mut method);
    let catch_pos = method
        .get_blocks()
        .iter()
        .position(|b| b.get_exception_catch_local().is_some())
        .unwrap();
    let ret_pos = method
        .get_blocks()
        .iter()
        .position(|b| matches!(b.get_terminator(), JirTerminator::Return(_)))
        .unwrap();
    assert!(
        catch_pos < ret_pos,
        "merging catch block must appear before its merge/return continuation (no backward jump)"
    );
    assert!(
        method.get_exception_handlers().len() >= 2,
        "try handler should extend over trap-free post-try blocks"
    );
}
