mod casts;
mod dispatch;
mod handlers;

use super::*;
use crate::{JdkSymbols, MethodSignature};

fn block(id: u32, stmts: Vec<JirStmt>, end: JirTerminator) -> JirBlock {
    JirBlock::new(BlockId(id), 100 + u64::from(id) * 10, stmts, end)
}
fn method(blocks: Vec<JirBlock>, catches: Vec<JirExceptionHandler>) -> JirMethod {
    JirMethod::new(
        "example".into(),
        MethodSignature::new(vec![], JavaType::Void, true),
        0x0009,
        100,
        vec![],
        blocks,
        catches,
        false,
    )
}
fn int(i: u32) -> JirExpr {
    JirExpr::Local(LocalId(i), JavaType::Int)
}
fn set(i: u32, expr: JirExpr) -> JirStmt {
    JirStmt::Assign {
        dst: LocalId(i),
        expr,
    }
}
fn go(i: u32) -> JirTerminator {
    JirTerminator::Goto(BlockId(i))
}
fn branch(lhs: JirExpr, cmp: JirCmp, rhs: JirExpr, yes: u32, no: u32) -> JirTerminator {
    JirTerminator::CondBranch {
        lhs,
        cmp,
        rhs,
        true_target: BlockId(yes),
        false_target: BlockId(no),
    }
}
fn catch(t: u32, h: u32, ty: Option<&str>) -> JirExceptionHandler {
    JirExceptionHandler::new(BlockId(t), BlockId(h), ty.map(str::to_owned))
}
fn add(i: u32, n: i32) -> JirStmt {
    set(
        i,
        JirExpr::Binary {
            op: BinaryOp::Add,
            lhs: Box::new(int(i)),
            rhs: Box::new(JirExpr::ConstInt(n)),
            java_type: JavaType::Int,
        },
    )
}

#[test]
fn signed_comparison_needs_all_initializers_and_a_non_wrapping_increment() {
    let counter = |first: i32, step: i32, cmp: JirCmp, swap: bool| {
        let (yes, no) = if swap { (5, 4) } else { (4, 5) };
        let mut m = method(
            vec![
                block(
                    0,
                    vec![],
                    branch(int(0), JirCmp::Eq, JirExpr::ConstInt(0), 1, 2),
                ),
                block(1, vec![set(1, JirExpr::ConstInt(first))], go(3)),
                block(2, vec![set(1, JirExpr::ConstInt(2))], go(3)),
                block(
                    3,
                    vec![],
                    branch(int(1), cmp, JirExpr::ConstInt(i32::MAX), yes, no),
                ),
                block(4, vec![add(1, step)], go(3)),
                block(5, vec![], JirTerminator::Return(None)),
            ],
            vec![],
        );
        assert_eq!(CfgSimplifyPass::structure_and_detect_loops(&mut m, true), 1);
        let header = m
            .get_blocks()
            .iter()
            .find(|b| b.get_source_va() == 130)
            .unwrap();
        let JirTerminator::CondBranch { cmp, .. } = header.get_terminator() else {
            panic!()
        };
        *cmp
    };
    use JirCmp::*;
    assert_eq!(counter(0, 1, UnsignedLt, false), Lt);
    assert_eq!(counter(0, 1, UnsignedGe, true), Ge);
    assert_eq!(counter(-1, 1, UnsignedLt, false), UnsignedLt);
    assert_eq!(counter(0, 2, UnsignedLt, false), UnsignedLt);
    assert_eq!(counter(0, 1, UnsignedLe, false), UnsignedLe);
    assert_eq!(counter(0, 1, UnsignedLt, true), UnsignedLt);
}

#[test]
fn factors_a_diamond_without_moving_writes_across_their_use() {
    let init = set(1, JirExpr::ConstInt(7));
    let read = set(2, int(3));
    let diamond = |cond| {
        method(
            vec![
                block(
                    0,
                    vec![],
                    branch(int(cond), JirCmp::Ne, JirExpr::ConstInt(0), 1, 2),
                ),
                block(1, vec![init.clone(), read.clone()], go(3)),
                block(2, vec![init.clone(), add(3, 2), read.clone()], go(3)),
                block(3, vec![], JirTerminator::Return(None)),
            ],
            vec![],
        )
    };
    let mut m = diamond(0);
    assert!(CfgSimplifyPass::factor_diamond_assignments(&mut m));
    let b = m.get_blocks();
    assert_eq!(b[0].get_stmts(), std::slice::from_ref(&init));
    assert!(b[1].get_stmts().is_empty());
    assert_eq!(b[2].get_stmts(), [add(3, 2)]);
    assert_eq!(b[3].get_stmts(), std::slice::from_ref(&read));
    assert!(!CfgSimplifyPass::factor_diamond_assignments(&mut diamond(
        1
    )));
    let mut protected = diamond(0);
    protected
        .get_exception_handlers_mut()
        .push(catch(0, 3, None));
    assert!(!CfgSimplifyPass::factor_diamond_assignments(&mut protected));
}

#[test]
fn separate_exception_entry_preserves_the_ordinary_predecessors_local() {
    let ex = LocalId(2);
    let mut m = method(
        vec![
            block(0, vec![], go(1)),
            block(1, vec![set(2, JirExpr::ConstNull)], go(2)).with_exception_catch(Some(ex)),
            block(2, vec![], JirTerminator::Return(None)).with_exception_catch(Some(ex)),
        ],
        vec![catch(0, 2, None)],
    );
    CfgSimplifyPass::separate_handler_entries(&mut m);
    CfgSimplifyPass::separate_handler_entries(&mut m);
    let b = m.get_blocks();
    assert_eq!(b.len(), 4);
    assert_eq!(b[1].get_exception_catch_local(), None);
    assert_eq!(b[2].get_exception_catch_local(), None);
    assert_eq!(b[1].get_terminator(), &go(2));
    assert_eq!(b[3].get_terminator(), &go(2));
    assert_eq!(b[3].get_exception_catch_local(), Some(ex));
    assert_eq!(
        m.get_exception_handlers()[0].get_handler_block(),
        b[3].get_id()
    );
}

#[test]
fn try_gaps_require_the_same_ordered_handlers_and_no_observable_traps() {
    let bridge = |mid: JirStmt, reverse: bool| {
        let mut catches = vec![
            catch(0, 3, Some("p/Specific")),
            catch(0, 4, None),
            catch(2, 3, Some("p/Specific")),
            catch(2, 4, None),
        ];
        if reverse {
            catches[2..].reverse();
        }
        let mut m = method(
            vec![
                block(0, vec![], go(1)),
                block(1, vec![mid], go(2)),
                block(2, vec![], JirTerminator::Return(None)),
                block(3, vec![], JirTerminator::Return(None)),
                block(4, vec![], JirTerminator::Return(None)),
            ],
            catches,
        );
        CfgSimplifyPass::connect_try_regions(&mut m, &JdkSymbols::default());
        CfgSimplifyPass::build_try_signatures(&m).remove(&BlockId(1))
    };
    assert_eq!(
        bridge(add(0, 1), false),
        Some(vec![
            (BlockId(3), Some("p/Specific".into())),
            (BlockId(4), None)
        ])
    );
    assert!(bridge(add(0, 1), true).is_none());
    for e in [
        JirExpr::Binary {
            op: BinaryOp::Div,
            lhs: Box::new(int(2)),
            rhs: Box::new(int(1)),
            java_type: JavaType::Int,
        },
        JirExpr::ArrayLength(Box::new(JirExpr::ConstNull)),
        JirExpr::NewObject("p/Widget".into()),
        JirExpr::LoadStatic {
            owner: "p/Widget".into(),
            name: "size".into(),
            desc: "I".into(),
            java_type: JavaType::Int,
        },
    ] {
        assert!(bridge(set(0, e), false).is_none());
    }
}

#[test]
fn split_only_the_decision_before_protected_arms() {
    let read = set(0, JirExpr::ArrayLength(Box::new(JirExpr::ConstNull)));
    let test = branch(int(0), JirCmp::Ne, int(1), 1, 2);
    let mut m = method(
        vec![
            block(0, vec![read.clone()], test.clone()),
            block(1, vec![], go(3)),
            block(2, vec![], go(3)),
            block(3, vec![], JirTerminator::Return(None)),
            block(4, vec![], JirTerminator::Return(None)),
        ],
        vec![catch(1, 4, None), catch(2, 4, None)],
    );
    CfgSimplifyPass::include_try_decisions(&mut m, &JdkSymbols::default());
    assert_eq!(m.get_blocks()[0].get_stmts(), [read]);
    assert_eq!(m.get_blocks()[0].get_terminator(), &go(5));
    assert_eq!(m.get_blocks()[5].get_terminator(), &test);
    let sigs = CfgSimplifyPass::build_try_signatures(&m);
    assert!(!sigs.contains_key(&BlockId(0)));
    assert_eq!(sigs[&BlockId(5)], sigs[&BlockId(1)]);
}
