//! Recover signed counted loops when both operands are provably nonnegative.
use super::*;

impl CfgSimplifyPass {
    pub(super) fn simplify_unsigned_loop_bounds(
        method: &mut JirMethod,
        loop_list: &[(usize, BTreeSet<usize>, BTreeSet<usize>)],
        preds: &[Vec<usize>],
        handlers: &HashSet<usize>,
        ids: &HashMap<BlockId, usize>,
    ) {
        for (header, latches, body) in loop_list {
            let blocks = method.get_blocks();
            let JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } = blocks[*header].get_terminator()
            else {
                continue;
            };
            let signed = match cmp {
                JirCmp::UnsignedLt => JirCmp::Lt,
                JirCmp::UnsignedLe => JirCmp::Le,
                JirCmp::UnsignedGt => JirCmp::Gt,
                JirCmp::UnsignedGe => JirCmp::Ge,
                _ => continue,
            };
            let inside = |id| ids.get(id).is_some_and(|i| body.contains(i));
            let test = match (inside(true_target), inside(false_target)) {
                (true, false) => signed,
                (false, true) => signed.invert(),
                _ => continue,
            };
            // Normalize the *continuing* condition to i < limit. A <=
            // limit can wrap on the final increment if limit is MAX_VALUE.
            let (index, limit) = match test {
                JirCmp::Lt => (lhs, rhs),
                JirCmp::Gt => (rhs, lhs),
                _ => continue,
            };
            let JirExpr::Local(iv, JavaType::Int) = index else {
                continue;
            };
            let bound = match limit {
                JirExpr::ConstInt(n) if *n >= 0 => None,
                JirExpr::Local(id, ty) if ty.is_int_like() && id != iv => Some(*id),
                _ => continue,
            };
            if *header == 0
                || body.iter().any(|i| handlers.contains(i))
                || !Self::has_safe_increment(blocks, body, latches, *header, *iv, bound)
            {
                continue;
            }
            // Follow every entry path to its last assignment, including
            // diamonds before the header. A catch may observe a partial
            // assignment, so never walk backwards through a catch edge.
            let nonnegative_on_entry = |var: LocalId| {
                let mut pending: Vec<_> = preds[*header]
                    .iter()
                    .copied()
                    .filter(|i| !body.contains(i))
                    .collect();
                let mut seen = HashSet::new();
                let mut proved = false;
                while let Some(i) = pending.pop() {
                    if !seen.insert(i) {
                        continue;
                    }
                    if body.contains(&i) {
                        return false;
                    }
                    if let Some(def) = blocks[i]
                        .get_stmts()
                        .iter()
                        .rev()
                        .find(|s| s.defined_local() == Some(var))
                    {
                        match def {
                            JirStmt::Assign {
                                expr: JirExpr::ConstInt(n),
                                ..
                            } if *n >= 0 => {}
                            JirStmt::Assign {
                                expr: JirExpr::ArrayLength(_),
                                ..
                            } => {}
                            _ => return false,
                        }
                        proved = true;
                    } else if i == 0 || handlers.contains(&i) || preds[i].is_empty() {
                        return false;
                    } else {
                        pending.extend(&preds[i]);
                    }
                }
                proved
            };
            if nonnegative_on_entry(*iv) && bound.is_none_or(nonnegative_on_entry) {
                let mut term = blocks[*header].get_terminator().clone();
                if let JirTerminator::CondBranch { cmp, .. } = &mut term {
                    *cmp = signed;
                }
                method.get_blocks_mut()[*header].set_terminator(term);
            }
        }
    }

    fn has_safe_increment(
        blocks: &[JirBlock],
        body: &BTreeSet<usize>,
        latches: &BTreeSet<usize>,
        header: usize,
        iv: LocalId,
        bound: Option<LocalId>,
    ) -> bool {
        // On the only path which increments i, control returns to the
        // header immediately. Thus i <= limit after the increment, even
        // for limit == i32::MAX. No other store may change i or the bound.
        let mut increment = false;
        for &i in body {
            for stmt in blocks[i].get_stmts() {
                let Some(dst) = stmt.defined_local() else {
                    continue;
                };
                if Some(dst) == bound {
                    return false;
                }
                if dst != iv {
                    continue;
                }
                if increment
                    || i == header
                    || !latches.contains(&i)
                    || blocks[i].get_terminator() != &JirTerminator::Goto(blocks[header].get_id())
                {
                    return false;
                }
                let JirStmt::Assign {
                    expr:
                        JirExpr::Binary {
                            op: BinaryOp::Add,
                            lhs,
                            rhs,
                            java_type: JavaType::Int,
                        },
                    ..
                } = stmt
                else {
                    return false;
                };
                if !matches!((lhs.as_ref(),rhs.as_ref()),
                    (JirExpr::Local(id,JavaType::Int),JirExpr::ConstInt(1)) |
                    (JirExpr::ConstInt(1),JirExpr::Local(id,JavaType::Int)) if *id==iv)
                {
                    return false;
                }
                increment = true;
            }
        }
        increment
    }
}
