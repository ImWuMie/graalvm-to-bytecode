//! Local-variable liveness on normal and exceptional JIR edges.
use std::collections::{HashMap, HashSet};

use crate::jir::{BlockId, JirExpr, JirMethod, JirStmt, JirTerminator, LocalId};

pub(crate) struct Liveness {
    pub live_in: Vec<HashSet<LocalId>>,
    pub live_out: Vec<HashSet<LocalId>>,
    pub eh_live_in: Vec<HashSet<LocalId>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Analysis {
    Stackification,
    Outlining,
}

impl Liveness {
    pub(crate) fn for_stackification(method: &JirMethod) -> Self {
        let indices = method
            .get_blocks()
            .iter()
            .enumerate()
            .map(|(index, b)| (b.get_id(), index))
            .collect();
        Self::compute(method, &indices, Analysis::Stackification)
    }

    pub(crate) fn for_outlining(method: &JirMethod, indices: &HashMap<BlockId, usize>) -> Self {
        Self::compute(method, indices, Analysis::Outlining)
    }

    fn compute(method: &JirMethod, indices: &HashMap<BlockId, usize>, analysis: Analysis) -> Self {
        let blocks = method.get_blocks();
        let n = blocks.len();
        let mut uses = vec![HashSet::new(); n];
        let mut defs = vec![HashSet::new(); n];
        let mut successors = Vec::with_capacity(n);
        let mut handlers = vec![Vec::new(); n];
        let mut reads = HashSet::new();
        for (index, block) in blocks.iter().enumerate() {
            defs[index].extend(block.get_exception_catch_local());
            for stmt in block.get_stmts() {
                stmt.collect_uses(&mut reads);
                uses[index].extend(reads.drain().filter(|id| !defs[index].contains(id)));
                defs[index].extend(stmt.defined_local());
            }
            let term = block.get_terminator();
            term.collect_uses(&mut reads);
            uses[index].extend(reads.drain().filter(|id| !defs[index].contains(id)));
            let edges: Vec<_> = term
                .targets()
                .into_iter()
                .filter_map(|id| indices.get(&id).copied())
                .collect();
            successors.push(edges);
        }
        for handler in method.get_exception_handlers() {
            if let (Some(&source), Some(&target)) = (
                indices.get(&handler.get_try_block()),
                indices.get(&handler.get_handler_block()),
            ) && !handlers[source].contains(&target)
            {
                handlers[source].push(target);
            }
        }

        let mut live_in = vec![HashSet::new(); n];
        let mut live_out = vec![HashSet::new(); n];
        let mut eh_live_in = vec![HashSet::new(); n];
        let mut rounds = 0;
        loop {
            let mut changed = false;
            for i in (0..n).rev() {
                let mut normal = HashSet::new();
                for &target in &successors[i] {
                    normal.extend(live_in[target].iter().copied());
                }
                // An exception can leave a block before any of its writes.
                // Outlining conservatively carries all handler inputs.
                // Stackification excludes a local bound on handler entry.
                let mut exceptional = HashSet::new();
                for &handler in &handlers[i] {
                    let catch = blocks[handler].get_exception_catch_local();
                    for &id in &live_in[handler] {
                        if analysis == Analysis::Outlining || Some(id) != catch {
                            exceptional.insert(id);
                        }
                    }
                }
                let mut incoming = uses[i].clone();
                incoming.extend(normal.difference(&defs[i]).copied());
                incoming.extend(exceptional.iter().copied());
                if incoming != live_in[i] || normal != live_out[i] || exceptional != eh_live_in[i] {
                    live_in[i] = incoming;
                    live_out[i] = normal;
                    eh_live_in[i] = exceptional;
                    changed = true;
                }
            }
            // Preserve the stackifier's iteration budget. Outlining needs
            // the fixed point before selecting helper method parameters.
            rounds += 1;
            if !changed || (analysis == Analysis::Stackification && rounds == 64) {
                break;
            }
        }
        Self {
            live_in,
            live_out,
            eh_live_in,
        }
    }
}

impl JirExpr {
    pub(crate) fn collect_uses(&self, out: &mut impl Extend<LocalId>) {
        match self {
            JirExpr::Local(id, _) => {
                out.extend([*id]);
            }
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => object.collect_uses(out),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                array.collect_uses(out);
                index.collect_uses(out);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                lhs.collect_uses(out);
                rhs.collect_uses(out);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                lhs.collect_uses(out);
                rhs.collect_uses(out);
                true_val.collect_uses(out);
                false_val.collect_uses(out);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    a.collect_uses(out);
                }
            }
            JirExpr::ConstInt(_)
            | JirExpr::ConstLong(_)
            | JirExpr::ConstFloat(_)
            | JirExpr::ConstDouble(_)
            | JirExpr::ConstNull
            | JirExpr::ConstString(_)
            | JirExpr::ConstClass(_)
            | JirExpr::LoadStatic { .. }
            | JirExpr::NewObject(_) => {}
        }
    }
}

impl JirStmt {
    pub(crate) fn defined_local(&self) -> Option<LocalId> {
        match self {
            JirStmt::Assign { dst, .. }
            | JirStmt::StringConcat { dst, .. }
            | JirStmt::Invoke { dst: Some(dst), .. }
            | JirStmt::NewInstance { dst: Some(dst), .. } => Some(*dst),
            _ => None,
        }
    }

    pub(crate) fn collect_uses(&self, out: &mut impl Extend<LocalId>) {
        match self {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                expr.collect_uses(out);
            }
            JirStmt::StoreField { object, value, .. } => {
                object.collect_uses(out);
                value.collect_uses(out);
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                array.collect_uses(out);
                index.collect_uses(out);
                value.collect_uses(out);
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                for a in args {
                    a.collect_uses(out);
                }
            }
            JirStmt::DiagnosticStub { .. } => {}
        }
    }
}

impl JirTerminator {
    pub(crate) fn collect_uses(&self, out: &mut impl Extend<LocalId>) {
        match self {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                lhs.collect_uses(out);
                rhs.collect_uses(out);
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                e.collect_uses(out);
            }
            JirTerminator::TableSwitch { index, .. } => index.collect_uses(out),
            JirTerminator::LookupSwitch { key, .. } => key.collect_uses(out),
            JirTerminator::Goto(_)
            | JirTerminator::ThrowNew { .. }
            | JirTerminator::Return(None) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinaryOp, JavaType, JirBlock, JirExceptionHandler, JirLocal, MethodSignature};

    #[test]
    fn handler_reads_keep_the_previous_value_alive_across_a_store() {
        let old = LocalId(0);
        let result = LocalId(1);
        let exception = LocalId(2);
        let entry = BlockId(30);
        let done = BlockId(10);
        let catch = BlockId(20);
        let throwable = JavaType::Object("java/lang/Throwable".into());
        let blocks = vec![
            JirBlock::new(
                entry,
                0,
                vec![
                    JirStmt::Assign {
                        dst: old,
                        expr: JirExpr::Binary {
                            op: BinaryOp::Div,
                            lhs: Box::new(JirExpr::ConstInt(42)),
                            rhs: Box::new(JirExpr::ConstInt(0)),
                            java_type: JavaType::Int,
                        },
                    },
                    JirStmt::Assign {
                        dst: result,
                        expr: JirExpr::Local(old, JavaType::Int),
                    },
                ],
                JirTerminator::Goto(done),
            ),
            JirBlock::new(
                done,
                0,
                vec![],
                JirTerminator::Return(Some(JirExpr::Local(result, JavaType::Int))),
            ),
            JirBlock::new(
                catch,
                0,
                vec![JirStmt::Assign {
                    dst: result,
                    expr: JirExpr::InstanceOf {
                        expr: Box::new(JirExpr::Local(exception, throwable.clone())),
                        class_name: "java/lang/ArithmeticException".into(),
                    },
                }],
                JirTerminator::Return(Some(JirExpr::Local(old, JavaType::Int))),
            )
            .with_exception_catch(Some(exception)),
        ];
        let method = JirMethod::new(
            "read".into(),
            MethodSignature::new(vec![JavaType::Int], JavaType::Int, true),
            0x0009,
            0,
            vec![
                JirLocal::new(old, "original".into(), JavaType::Int, true),
                JirLocal::new(result, "result".into(), JavaType::Int, false),
                JirLocal::new(exception, "exception".into(), throwable, false),
            ],
            blocks,
            vec![JirExceptionHandler::new(entry, catch, None)],
            false,
        );
        let indices = HashMap::from([(entry, 0), (done, 1), (catch, 2)]);
        for live in [
            Liveness::for_stackification(&method),
            Liveness::for_outlining(&method, &indices),
        ] {
            assert_eq!(live.live_out[0], HashSet::from([result]));
            assert_eq!(live.eh_live_in[0], HashSet::from([old]));
            assert_eq!(live.live_in[0], HashSet::from([old]));
            assert_eq!(live.live_in[2], HashSet::from([old]));
        }
    }

    #[test]
    fn switch_successors_keep_duplicate_edges_and_the_default_last() {
        let key = JirExpr::Local(LocalId(0), JavaType::Int);
        let shared = BlockId(7);
        let fallback = BlockId(5);
        let table = JirTerminator::TableSwitch {
            index: key.clone(),
            low: 1,
            high: 2,
            targets: vec![shared, shared],
            default_target: fallback,
        };
        let lookup = JirTerminator::LookupSwitch {
            key,
            cases: vec![(1, shared), (42, shared)],
            default_target: fallback,
        };
        for switch in [table, lookup] {
            assert_eq!(switch.targets(), [shared, shared, fallback]);
            let mut reads = HashSet::new();
            switch.collect_uses(&mut reads);
            assert_eq!(reads, HashSet::from([LocalId(0)]));
        }
    }
}
