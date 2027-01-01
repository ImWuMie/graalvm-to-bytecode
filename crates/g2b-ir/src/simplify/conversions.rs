//! The JVM already saturates floating-to-integer casts and maps NaN to 0.
//! A native CVTT* instruction uses MIN as an indefinite result instead.
//! Only consume the correction diamond when both the machine parity test
//! and all four JIR outcomes agree with that lowering.
use super::*;
use crate::{MachineCfg, UnaryOp};
use g2b_arch::{ConditionCode, OpKind, Operand};

impl CfgSimplifyPass {
    pub(crate) fn recover_jvm_casts(method: &mut JirMethod, cfg: &MachineCfg) {
        let blocks = method.get_blocks();
        if blocks.len() < 6
            || !blocks.iter().any(|b| {
                matches!(
                    b.get_terminator(),
                    JirTerminator::CondBranch {
                        rhs: JirExpr::ConstLong(i64::MIN) | JirExpr::ConstInt(i32::MIN),
                        ..
                    }
                )
            })
        {
            return;
        }
        let by_id: HashMap<_, _> = blocks.iter().map(|b| (b.get_id(), b)).collect();
        let mut changes = Vec::new();
        for (idx, head) in blocks.iter().enumerate() {
            if let Some(join) = Self::conversion_join(head, &by_id, cfg) {
                changes.push((idx, join));
            }
        }
        if !changes.is_empty() {
            for (i, join) in changes {
                method.get_blocks_mut()[i].set_terminator(JirTerminator::Goto(join));
            }
            Self::prune_unreachable_blocks(method);
        }
    }

    fn conversion_join(
        head: &JirBlock,
        by_id: &HashMap<BlockId, &JirBlock>,
        cfg: &MachineCfg,
    ) -> Option<BlockId> {
        let JirTerminator::CondBranch {
            lhs: JirExpr::Local(result, _),
            rhs,
            cmp,
            true_target,
            false_target,
        } = head.get_terminator()
        else {
            return None;
        };
        let (slow, join) = match cmp {
            JirCmp::Eq => (*true_target, *false_target),
            JirCmp::Ne => (*false_target, *true_target),
            _ => return None,
        };
        let JirStmt::Assign {
            dst,
            expr: JirExpr::Unary { op, operand, .. },
        } = head.get_stmts().last()?
        else {
            return None;
        };
        if dst != result || !matches!(operand.as_ref(), JirExpr::Local(id,_) if id != result) {
            return None;
        }
        let wide = matches!(op, UnaryOp::D2L | UnaryOp::F2L);
        let zero = if wide {
            JirExpr::ConstLong(0)
        } else {
            JirExpr::ConstInt(0)
        };
        let cvt = match (op, rhs) {
            (UnaryOp::D2L, JirExpr::ConstLong(i64::MIN))
            | (UnaryOp::D2I, JirExpr::ConstInt(i32::MIN)) => OpKind::CvtTsd2Si,
            (UnaryOp::F2L, JirExpr::ConstLong(i64::MIN))
            | (UnaryOp::F2I, JirExpr::ConstInt(i32::MIN)) => OpKind::CvtTss2Si,
            _ => return None,
        };
        let test = by_id.get(&slow)?;
        let JirTerminator::CondBranch {
            lhs,
            rhs,
            true_target,
            false_target,
            ..
        } = test.get_terminator()
        else {
            return None;
        };
        if !test.get_stmts().is_empty() || lhs != operand.as_ref() || lhs != rhs {
            return None;
        }
        // Ordinary Java tests of MIN or x != x must remain intact. In the
        // native graph the truncating conversion branches to UCOMI x,x;
        // parity, not ordinary equality, selects the unordered (NaN) path.
        let native = cfg.get_blocks();
        let pred = &native[cfg.get_block_by_va(head.get_source_va())?];
        let idx = cfg.get_block_by_va(test.get_source_va())?;
        if !pred.successors.contains(&idx) {
            return None;
        }
        let mut tail = native[idx]
            .instructions
            .iter()
            .rev()
            .filter(|ins| ins.get_op() != OpKind::Nop);
        let branch = tail.next()?;
        let compare = tail.next()?;
        let expected = if cvt == OpKind::CvtTsd2Si {
            OpKind::UComiSd
        } else {
            OpKind::UComiSs
        };
        let [
            Operand::Reg { reg: left, .. },
            Operand::Reg { reg: right, .. },
        ] = compare.get_operands()
        else {
            return None;
        };
        if compare.get_op() != expected || left != right {
            return None;
        }
        let conversion = pred
            .instructions
            .iter()
            .rev()
            .find(|ins| ins.get_op() == cvt)?;
        let [
            Operand::Reg { width_bits, .. },
            Operand::Reg { reg: source, .. },
        ] = conversion.get_operands()
        else {
            return None;
        };
        if source != left || *width_bits != if wide { 64 } else { 32 } {
            return None;
        }
        // The parity condition is lost in JIR. Check both native successors
        // before reconstructing which arm represented the unordered case.
        let [Operand::BranchTarget(taken)] = branch.get_operands() else {
            return None;
        };
        if *taken != by_id.get(true_target)?.get_source_va()
            || branch.get_next_address() != by_id.get(false_target)?.get_source_va()
        {
            return None;
        }
        let (nan, sign) = match branch.get_op() {
            OpKind::Jcc(ConditionCode::Parity) => {
                (by_id.get(true_target)?, by_id.get(false_target)?)
            }
            OpKind::Jcc(ConditionCode::NoParity) => {
                (by_id.get(false_target)?, by_id.get(true_target)?)
            }
            _ => return None,
        };
        if !matches!(nan.get_stmts(),[JirStmt::Assign{dst,expr}] if dst==result && *expr==zero)
            || nan.get_terminator() != &JirTerminator::Goto(join)
            || !sign.get_stmts().is_empty()
        {
            return None;
        }
        let JirTerminator::CondBranch {
            lhs,
            rhs,
            cmp,
            true_target,
            false_target,
        } = sign.get_terminator()
        else {
            return None;
        };
        if lhs != operand.as_ref()
            || !matches!(rhs, JirExpr::ConstDouble(0.0) | JirExpr::ConstFloat(0.0))
        {
            return None;
        }
        let positive = match cmp {
            JirCmp::UnsignedLe | JirCmp::Le if *true_target == join => by_id.get(false_target)?,
            JirCmp::UnsignedGt | JirCmp::Gt if *false_target == join => by_id.get(true_target)?,
            _ => return None,
        };
        let [
            JirStmt::Assign {
                dst,
                expr:
                    JirExpr::Unary {
                        op: UnaryOp::BitNot,
                        operand,
                        ..
                    },
            },
        ] = positive.get_stmts()
        else {
            return None;
        };
        (dst == result
            && matches!(operand.as_ref(),JirExpr::Local(id,_) if id==result)
            && positive.get_terminator() == &JirTerminator::Goto(join))
            .then_some(join)
    }
}
