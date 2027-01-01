use super::*;
use crate::{MachineBlock, MachineCfg, UnaryOp};
use g2b_arch::{ConditionCode, DecodedInstruction, OpKind, Operand, RegId};

fn native(op: OpKind, target: u64) -> MachineCfg {
    let ins = |va, len, op, ops| DecodedInstruction::new(va, len, op, ops, String::new(), false);
    let reg = |reg| Operand::Reg {
        reg,
        width_bits: 64,
    };
    let x = reg(RegId::Xmm0);
    let native_block = |id, instructions, successors| MachineBlock {
        id,
        start_va: 100 + 10 * id as u64,
        instructions,
        successors,
        exception_targets: vec![],
        tlab_alloc: None,
        jump_table: None,
        write_barrier_cut: None,
    };
    MachineCfg::from_blocks(
        vec![
            native_block(
                0,
                vec![
                    ins(100, 4, OpKind::CvtTsd2Si, vec![reg(RegId::Rax), x]),
                    ins(
                        104,
                        4,
                        OpKind::Cmp,
                        vec![reg(RegId::Rax), Operand::Imm(i64::MIN)],
                    ),
                    ins(
                        108,
                        2,
                        OpKind::Jcc(ConditionCode::Eq),
                        vec![Operand::BranchTarget(110)],
                    ),
                ],
                vec![1, 5],
            ),
            native_block(
                1,
                vec![
                    ins(110, 4, OpKind::UComiSd, vec![x, x]),
                    ins(114, 6, op, vec![Operand::BranchTarget(target)]),
                ],
                vec![3, 2],
            ),
            native_block(2, vec![], vec![5]),
            native_block(3, vec![], vec![5, 4]),
            native_block(4, vec![], vec![5]),
            native_block(5, vec![], vec![]),
        ],
        0,
    )
}

fn assert_same_code(a: &[JirBlock], b: &[JirBlock]) {
    assert_eq!(a.len(), b.len());
    for (left, right) in a.iter().zip(b) {
        assert_eq!(left.get_id(), right.get_id());
        assert_eq!(left.get_stmts(), right.get_stmts());
        assert_eq!(left.get_terminator(), right.get_terminator());
    }
}

fn correction() -> JirMethod {
    let d = JirExpr::Local(LocalId(1), JavaType::Double);
    let l = JirExpr::Local(LocalId(2), JavaType::Long);
    let assign = |op, expr| {
        set(
            2,
            JirExpr::Unary {
                op,
                operand: Box::new(expr),
                java_type: JavaType::Long,
            },
        )
    };
    method(
        vec![
            block(
                0,
                vec![assign(UnaryOp::D2L, d.clone())],
                branch(l.clone(), JirCmp::Eq, JirExpr::ConstLong(i64::MIN), 1, 5),
            ),
            block(1, vec![], branch(d.clone(), JirCmp::Ne, d.clone(), 3, 2)),
            block(2, vec![set(2, JirExpr::ConstLong(0))], go(5)),
            block(
                3,
                vec![],
                branch(d, JirCmp::UnsignedLe, JirExpr::ConstDouble(0.0), 5, 4),
            ),
            block(4, vec![assign(UnaryOp::BitNot, l)], go(5)),
            block(5, vec![], JirTerminator::Return(None)),
        ],
        vec![],
    )
}

#[test]
fn folds_exact_native_correction_into_the_jvm_cast() {
    let mut m = correction();
    CfgSimplifyPass::recover_jvm_casts(&mut m, &native(OpKind::Jcc(ConditionCode::NoParity), 130));
    assert_eq!(m.get_blocks().len(), 2);
    assert_eq!(m.get_blocks()[0].get_terminator(), &go(5));
    assert_eq!(
        m.get_blocks()[0].get_stmts(),
        correction().get_blocks()[0].get_stmts()
    );
}

#[test]
fn leaves_ordinary_min_tests_and_observable_corrections_intact() {
    for (op, target) in [
        (ConditionCode::Eq, 130),
        (ConditionCode::Parity, 130),
        (ConditionCode::NoParity, 120),
    ] {
        let mut m = correction();
        CfgSimplifyPass::recover_jvm_casts(&mut m, &native(OpKind::Jcc(op), target));
        assert_same_code(m.get_blocks(), correction().get_blocks());
    }
    for index in 1..=4 {
        let mut m = correction();
        m.get_blocks_mut()[index]
            .get_stmts_mut()
            .push(set(4, JirExpr::ConstInt(9)));
        let old = m.get_blocks().to_vec();
        CfgSimplifyPass::recover_jvm_casts(
            &mut m,
            &native(OpKind::Jcc(ConditionCode::NoParity), 130),
        );
        assert_same_code(m.get_blocks(), &old);
    }
}
