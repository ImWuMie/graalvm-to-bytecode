use super::*;

fn throw() -> JirTerminator {
    JirTerminator::ThrowNew {
        exception_class: "p/Fault".into(),
        message: None,
    }
}

#[test]
fn a_shared_cleanup_requires_a_non_null_value_on_every_handler_path() {
    let new_object = || JirExpr::NewObject("test/Resource".into());
    let resource = || JirExpr::Local(LocalId(1), JavaType::Object("test/Resource".into()));
    let cleanup = |recovery| {
        let mut m = method(
            vec![
                block(0, vec![set(1, new_object())], go(3)),
                block(1, vec![set(1, recovery)], go(2)),
                block(2, vec![set(2, resource())], go(3)),
                block(
                    3,
                    vec![],
                    branch(resource(), JirCmp::Ne, JirExpr::ConstNull, 4, 5),
                ),
                block(4, vec![], JirTerminator::Return(None)),
                block(5, vec![], JirTerminator::Return(None)),
            ],
            vec![catch(0, 1, Some("java/io/IOException"))],
        );
        CfgSimplifyPass::eliminate_redundant_guards(&mut m, &SimplifyContext::default());
        m.get_blocks()[3].get_terminator().clone()
    };
    assert!(matches!(
        cleanup(JirExpr::ConstNull),
        JirTerminator::CondBranch { .. }
    ));
    assert_eq!(cleanup(new_object()), go(4));
}

#[test]
fn a_handler_cannot_reuse_a_length_from_a_failed_array_access() {
    let array = JirExpr::Local(LocalId(1), JavaType::Array(Box::new(JavaType::Int)));
    let m = method(
        vec![
            block(
                0,
                vec![set(2, JirExpr::ArrayLength(Box::new(array)))],
                go(2),
            ),
            block(1, vec![], go(2)),
            block(2, vec![], JirTerminator::Return(None)),
        ],
        vec![catch(0, 1, None)],
    );
    let ids = HashMap::from([(BlockId(0), 0), (BlockId(1), 1), (BlockId(2), 2)]);
    let (nn, lengths) = CfgSimplifyPass::analyze_null_and_lengths(&m, &ids, None, 3);
    assert!(nn[0].contains(&LocalId(1)));
    assert_eq!(lengths[0].get(&LocalId(2)), Some(&LocalId(1)));
    assert!(!nn[2].contains(&LocalId(1)));
    assert!(lengths[2].is_empty());
}

#[test]
fn loop_carried_nulls_reach_the_guard_before_it_is_simplified() {
    let local = |id| JirExpr::Local(LocalId(id), JavaType::Object("test/Resource".into()));
    let count = 24;
    let init = (1..=count)
        .map(|id| set(id, JirExpr::NewObject("test/Resource".into())))
        .collect();
    // Each iteration propagates a possible null back by one more local.
    let mut shift: Vec<_> = (1..count).map(|id| set(id, local(id + 1))).collect();
    shift.push(set(count, JirExpr::ConstNull));
    let mut m = method(
        vec![
            block(0, init, go(1)),
            block(
                1,
                shift,
                branch(int(0), JirCmp::Eq, JirExpr::ConstInt(0), 1, 2),
            ),
            block(
                2,
                vec![],
                branch(local(1), JirCmp::Ne, JirExpr::ConstNull, 3, 4),
            ),
            block(3, vec![], JirTerminator::Return(None)),
            block(4, vec![], JirTerminator::Return(None)),
        ],
        vec![],
    );
    assert_eq!(
        CfgSimplifyPass::eliminate_redundant_guards(&mut m, &SimplifyContext::default()),
        0
    );
}

#[test]
fn a_pair_of_throws_has_a_fallthrough_edge() {
    let mut m = method(
        vec![
            block(0, vec![], branch(int(0), JirCmp::Eq, int(1), 3, 1)),
            block(1, vec![], branch(int(0), JirCmp::Lt, int(2), 2, 4)),
            block(2, vec![], throw()),
            block(3, vec![], JirTerminator::Return(None)),
            block(4, vec![], throw()),
        ],
        vec![],
    );
    CfgSimplifyPass::structure_and_detect_loops(&mut m, true);
    let pos = m
        .get_blocks()
        .iter()
        .position(|b| b.get_source_va() == 110)
        .unwrap();
    let targets = m.get_blocks()[pos].get_terminator().targets();
    assert!(targets.contains(&m.get_blocks()[pos + 1].get_id()));
}

#[test]
fn independent_switch_arms_have_local_catch_pads_and_one_body() {
    let ex = LocalId(7);
    let mut m = method(
        vec![
            block(
                0,
                vec![],
                JirTerminator::LookupSwitch {
                    key: int(0),
                    cases: vec![(1, BlockId(1)), (3, BlockId(2))],
                    default_target: BlockId(3),
                },
            ),
            block(1, vec![add(1, 1)], go(3)),
            block(2, vec![add(1, 2)], go(3)),
            block(3, vec![], JirTerminator::Return(None)),
            block(4, vec![], go(5)).with_exception_catch(Some(ex)),
            block(5, vec![add(1, 3)], JirTerminator::Return(None)),
        ],
        vec![catch(1, 4, None), catch(2, 4, None)],
    );
    CfgSimplifyPass::structure_and_detect_loops(&mut m, true);
    let b = m.get_blocks();
    let catches = m.get_exception_handlers();
    assert_eq!(catches.len(), 2);
    assert_ne!(
        catches[0].get_handler_block(),
        catches[1].get_handler_block()
    );
    for h in catches {
        let pad = &b[h.get_handler_block().0 as usize];
        assert_eq!(pad.get_id().0, h.get_try_block().0 + 1);
        assert_eq!(pad.get_exception_catch_local(), Some(ex));
        let JirTerminator::Goto(dest) = pad.get_terminator() else {
            panic!()
        };
        assert_eq!(b[dest.0 as usize].get_source_va(), 150);
    }
    for (i, block) in b.iter().enumerate() {
        assert_eq!(block.get_id().0 as usize, i);
        assert!(
            block
                .get_terminator()
                .targets()
                .iter()
                .all(|t| (t.0 as usize) < b.len())
        );
    }
}

#[test]
fn cast_failure_must_forward_the_exact_exception_and_no_live_temporary() {
    let ex = LocalId(2);
    let class = "java/lang/ClassCastException".to_string();
    let temp = JirExpr::Local(LocalId(1), JavaType::Object(class.clone()));
    let mut m = method(
        vec![
            block(0, vec![], go(1)),
            block(
                1,
                vec![set(1, JirExpr::NewObject(class)), set(2, temp.clone())],
                go(3),
            ),
            block(2, vec![], go(3)).with_exception_catch(Some(ex)),
            block(3, vec![], JirTerminator::Return(None)),
        ],
        vec![catch(0, 2, None)],
    );
    assert!(CfgSimplifyPass::forwards_cast_failure(&m, 1, 2));
    m.get_blocks_mut()[3].set_terminator(JirTerminator::Rethrow(temp));
    assert!(!CfgSimplifyPass::forwards_cast_failure(&m, 1, 2));
    m.get_blocks_mut()[3].set_terminator(JirTerminator::Return(None));
    m.get_blocks_mut()[1].get_stmts_mut().push(add(4, 1));
    assert!(!CfgSimplifyPass::forwards_cast_failure(&m, 1, 2));
}

#[test]
fn a_protected_rethrow_must_not_be_bypassed_by_typed_catch_recovery() {
    let ex = JirExpr::Local(LocalId(3), JavaType::Object("java/lang/Throwable".into()));
    let test = JirExpr::InstanceOf {
        expr: Box::new(ex.clone()),
        class_name: "p/Specific".into(),
    };
    let mut m = method(
        vec![
            block(0, vec![], JirTerminator::Return(None)),
            block(1, vec![], go(2)).with_exception_catch(Some(LocalId(3))),
            block(
                2,
                vec![],
                branch(test, JirCmp::Eq, JirExpr::ConstInt(1), 3, 4),
            ),
            block(3, vec![add(1, 2)], JirTerminator::Return(None)),
            block(4, vec![], JirTerminator::Rethrow(ex)),
            block(5, vec![], JirTerminator::Return(None)),
        ],
        vec![catch(0, 1, None), catch(4, 5, None)],
    );
    assert!(!CfgSimplifyPass::recover_typed_exception_handlers(&mut m));
    m.get_exception_handlers_mut().pop();
    assert!(CfgSimplifyPass::recover_typed_exception_handlers(&mut m));
    let h = &m.get_exception_handlers()[0];
    assert_eq!(h.get_catch_type(), Some("p/Specific"));
    assert_eq!(h.get_handler_block(), BlockId(3));
}

#[test]
fn nested_catches_use_distinct_stores_for_one_shared_body() {
    let ex = LocalId(7);
    let mut m = method(
        vec![
            block(0, vec![add(1, 1)], go(1)),
            block(1, vec![add(1, 2)], go(4)),
            block(2, vec![add(1, 3)], go(3)).with_exception_catch(Some(LocalId(6))),
            block(3, vec![add(1, 4)], go(4)),
            block(4, vec![], JirTerminator::Return(None)),
            block(5, vec![add(1, 5)], branch(int(1), JirCmp::Eq, int(2), 4, 6))
                .with_exception_catch(Some(ex)),
            block(6, vec![], JirTerminator::Return(None)),
        ],
        vec![
            catch(0, 2, Some("p/Inner")),
            catch(0, 5, Some("p/Outer")),
            catch(1, 5, Some("p/Outer")),
            catch(3, 5, Some("p/Outer")),
        ],
    );
    let mut cleanup = m.clone();
    for h in &mut cleanup.get_exception_handlers_mut()[1..] {
        *h = JirExceptionHandler::new(h.get_try_block(), h.get_handler_block(), None);
    }
    CfgSimplifyPass::structure_and_detect_loops(&mut cleanup, true);
    let shared = cleanup.get_exception_handlers();
    assert_eq!(shared[1].get_handler_block(), shared[3].get_handler_block());
    CfgSimplifyPass::structure_and_detect_loops(&mut m, true);
    let handlers = m.get_exception_handlers();
    let b = m.get_blocks();
    assert_eq!(handlers[0].get_catch_type(), Some("p/Inner"));
    let outer = handlers[1].get_handler_block();
    let nested = handlers[3].get_handler_block();
    assert_eq!(handlers[2].get_handler_block(), outer);
    assert_ne!(outer, nested);
    let body = b
        .iter()
        .find(|blk| blk.get_source_va() == 150 && !blk.get_stmts().is_empty())
        .unwrap();
    assert!(body.get_exception_catch_local().is_none());
    for h in [outer, nested] {
        let pad = &b[h.0 as usize];
        assert_eq!(pad.get_exception_catch_local(), Some(ex));
        assert_eq!(pad.get_terminator(), &JirTerminator::Goto(body.get_id()));
    }
}

#[test]
fn a_shared_handler_with_different_stack_types_has_one_store_per_type() {
    let ex = LocalId(2);
    let mut m = method(
        vec![
            block(0, vec![], go(1)),
            block(1, vec![], JirTerminator::Return(None)),
            block(2, vec![add(1, 2)], branch(int(0), JirCmp::Ne, int(1), 1, 3))
                .with_exception_catch(Some(ex)),
            block(3, vec![], JirTerminator::Return(None)),
        ],
        vec![catch(0, 2, Some("p/First")), catch(0, 2, Some("p/Second"))],
    );
    CfgSimplifyPass::structure_and_detect_loops(&mut m, true);
    let h = m.get_exception_handlers();
    assert_eq!(h[0].get_catch_type(), Some("p/First"));
    assert_eq!(h[1].get_catch_type(), Some("p/Second"));
    assert_ne!(h[0].get_handler_block(), h[1].get_handler_block());
    for entry in h {
        let pad = &m.get_blocks()[entry.get_handler_block().0 as usize];
        assert_eq!(pad.get_exception_catch_local(), Some(ex));
        assert!(matches!(pad.get_terminator(), JirTerminator::Goto(_)));
    }
}

#[test]
fn implicit_cast_on_a_local_load_or_store_is_not_a_safe_try_gap() {
    let object = JavaType::Object("java/lang/Object".into());
    let string = JavaType::Object("java/lang/String".into());
    for read in [object.clone(), string.clone()] {
        let mut m = method(
            vec![
                block(0, vec![], go(1)),
                block(1, vec![set(1, JirExpr::Local(LocalId(0), read))], go(2)),
                block(2, vec![], JirTerminator::Return(None)),
                block(3, vec![], JirTerminator::Return(None)),
            ],
            vec![catch(0, 3, None), catch(2, 3, None)],
        );
        m.get_locals_mut().extend([
            crate::JirLocal::new(LocalId(0), "arg".into(), object.clone(), true),
            crate::JirLocal::new(LocalId(1), "s".into(), string.clone(), false),
        ]);
        CfgSimplifyPass::connect_try_regions(&mut m, &JdkSymbols::default());
        assert_eq!(m.get_exception_handlers().len(), 2);
    }
}
