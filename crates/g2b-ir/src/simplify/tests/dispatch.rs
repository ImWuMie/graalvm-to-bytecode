use super::*;

fn mixed_dispatch() -> JirMethod {
    let mut blocks = vec![
        block(
            0,
            vec![],
            branch(int(0), JirCmp::UnsignedLt, JirExpr::ConstInt(5), 1, 2),
        ),
        block(
            1,
            vec![],
            JirTerminator::TableSwitch {
                index: int(0),
                low: -1,
                high: 5,
                targets: vec![
                    BlockId(8),
                    BlockId(4),
                    BlockId(4),
                    BlockId(5),
                    BlockId(7),
                    BlockId(4),
                    BlockId(8),
                ],
                default_target: BlockId(7),
            },
        ),
        block(
            2,
            vec![],
            branch(JirExpr::ConstInt(i32::MIN), JirCmp::Eq, int(0), 6, 3),
        ),
        block(
            3,
            vec![],
            JirTerminator::LookupSwitch {
                key: int(0),
                cases: vec![(-9, BlockId(5)), (1, BlockId(8)), (i32::MAX, BlockId(6))],
                default_target: BlockId(7),
            },
        ),
    ];
    for i in 4..=8 {
        blocks.push(block(
            i,
            vec![],
            JirTerminator::Return(Some(JirExpr::ConstInt(i as i32))),
        ))
    }
    method(blocks, vec![])
}

#[test]
fn combines_only_reachable_cases_of_mixed_signed_and_unsigned_dispatch() {
    let mut m = mixed_dispatch();
    assert_eq!(CfgSimplifyPass::recognize_switches(&mut m), 1);
    let JirTerminator::LookupSwitch {
        key,
        cases,
        default_target,
    } = m.get_blocks()[0].get_terminator()
    else {
        panic!()
    };
    assert_eq!(*key, int(0));
    assert_eq!(*default_target, BlockId(7));
    assert_eq!(
        cases,
        &[
            (i32::MIN, BlockId(6)),
            (-9, BlockId(5)),
            (0, BlockId(4)),
            (1, BlockId(4)),
            (2, BlockId(5)),
            (4, BlockId(4)),
            (i32::MAX, BlockId(6))
        ]
    );
    CfgSimplifyPass::prune_unreachable_blocks(&mut m);
    assert_eq!(m.get_blocks().len(), 5);
}

#[test]
fn retains_stores_separate_try_regions_and_large_integer_ranges() {
    for mode in 0..3 {
        let mut m = mixed_dispatch();
        match mode {
            0 => m.get_blocks_mut()[2].get_stmts_mut().push(add(3, 1)),
            1 => m.get_exception_handlers_mut().push(catch(2, 7, None)),
            _ => m.get_blocks_mut()[0].set_terminator(branch(
                int(0),
                JirCmp::Lt,
                JirExpr::ConstInt(0),
                4,
                2,
            )),
        }
        CfgSimplifyPass::recognize_switches(&mut m);
        CfgSimplifyPass::prune_unreachable_blocks(&mut m);
        assert!(m.get_blocks().iter().any(|b| b.get_id() == BlockId(2)));
        if mode == 2 {
            assert!(matches!(
                m.get_blocks()[0].get_terminator(),
                JirTerminator::CondBranch { .. }
            ));
        }
    }
}
