//! A native dispatch can mix comparisons with several jump tables. Rebuild
//! one switch only when the entire dispatch reads a single unchanged local.
use super::*;

const MIN: i64 = i32::MIN as i64;
const END: i64 = i32::MAX as i64 + 1;

struct Dispatch<'a> {
    by_id: HashMap<BlockId, &'a JirBlock>,
    preds: HashMap<BlockId, usize>,
    handlers: HashSet<BlockId>,
    protected: TrySignatures,
}

impl Dispatch<'_> {
    /// Every comparison and switch has a constant result between successive
    /// cuts. Split at zero as well, for the discontinuity of unsigned order.
    /// Use i64 half-open endpoints to handle both i32 extrema without wrapping.
    fn recover(&self, root: BlockId, key: LocalId) -> Option<(JirTerminator, HashSet<BlockId>)> {
        let mut cuts = vec![MIN, 0, END];
        let mut internal = HashSet::new();
        let mut pending = vec![root];
        let mut comparisons = 0;
        let mut table_bytes = 0;
        while let Some(id) = pending.pop() {
            let block = self.by_id.get(&id)?;
            if id != root
                && (self.handlers.contains(&id)
                    || self.preds.get(&id) != Some(&1)
                    || self.protected.get(&id) != self.protected.get(&root)
                    || !block.get_stmts().is_empty())
            {
                continue;
            }
            if internal.contains(&id) || internal.len() >= 128 {
                return None;
            }
            let term = block.get_terminator();
            if let Some((var, _, c, yes, no)) = CfgSimplifyPass::extract_int_key_branch(term) {
                if var != key || yes == no {
                    continue;
                }
                cuts.extend([i64::from(c), i64::from(c) + 1]);
                pending.extend([yes, no]);
                comparisons += 1;
            } else {
                match term {
                    JirTerminator::TableSwitch {
                        index: JirExpr::Local(var, ty),
                        low,
                        high,
                        targets,
                        ..
                    } if *var == key && ty.is_int_like() => {
                        let end = i64::from(*high) + 1;
                        if end - i64::from(*low) != targets.len() as i64 || targets.len() > 4096 {
                            return None;
                        }
                        cuts.extend(i64::from(*low)..=end);
                        table_bytes += 12 + 4 * targets.len();
                    }
                    JirTerminator::LookupSwitch {
                        key: JirExpr::Local(var, ty),
                        cases,
                        ..
                    } if *var == key && ty.is_int_like() => {
                        if cases.len() > 4096 || cases.windows(2).any(|w| w[0].0 >= w[1].0) {
                            return None;
                        }
                        for &(c, _) in cases {
                            cuts.extend([i64::from(c), i64::from(c) + 1]);
                        }
                        table_bytes += 8 + 8 * cases.len();
                    }
                    _ => continue,
                }
            }
            internal.insert(id);
        }
        if comparisons == 0 || (comparisons < 3 && table_bytes == 0) {
            return None;
        }
        cuts.sort_unstable();
        cuts.dedup();
        let mut leaves = Vec::new();
        let mut weights = BTreeMap::new();
        for w in cuts.windows(2) {
            let (lo, end) = (w[0], w[1]);
            let value = lo as i32;
            let mut target = root;
            let mut remaining = internal.len();
            while internal.contains(&target) {
                remaining = remaining.checked_sub(1)?;
                target = Self::step(self.by_id[&target].get_terminator(), value)?;
            }
            leaves.push((lo..end, target));
            *weights.entry(target).or_insert(0i64) += end - lo;
        }
        // The overwhelmingly most frequent destination over the whole i32
        // domain is the default. Never enumerate an unbounded range or turn
        // a small pair of range tests into a large jump table.
        let (&default_target, &coverage) = weights.iter().max_by_key(|&(_, weight)| weight)?;
        let count = usize::try_from(END - MIN - coverage).ok()?;
        if !(3..=4096).contains(&count) {
            return None;
        }
        let mut cases = Vec::with_capacity(count);
        for (range, target) in leaves {
            if target != default_target {
                cases.extend(range.map(|k| (k as i32, target)));
            }
        }
        let low = cases.first()?.0;
        let high = cases.last()?.0;
        let span = i64::from(high) - i64::from(low) + 1;
        let table_size = 12 + span * 4;
        let lookup_size = 8 + count as i64 * 8;
        if table_size.min(lookup_size) > (table_bytes + 8 * comparisons + 12) as i64 {
            return None;
        }
        let key = JirExpr::Local(key, JavaType::Int);
        let term = if table_size <= lookup_size {
            let mut targets = vec![default_target; span as usize];
            for (k, t) in cases {
                targets[(k - low) as usize] = t;
            }
            JirTerminator::TableSwitch {
                index: key,
                low,
                high,
                targets,
                default_target,
            }
        } else {
            JirTerminator::LookupSwitch {
                key,
                cases,
                default_target,
            }
        };
        Some((term, internal))
    }

    fn step(term: &JirTerminator, value: i32) -> Option<BlockId> {
        match term {
            JirTerminator::TableSwitch {
                low,
                targets,
                default_target,
                ..
            } => {
                let i = value.wrapping_sub(*low) as u32 as usize;
                Some(targets.get(i).copied().unwrap_or(*default_target))
            }
            JirTerminator::LookupSwitch {
                cases,
                default_target,
                ..
            } => Some(
                cases
                    .binary_search_by_key(&value, |case| case.0)
                    .map_or(*default_target, |i| cases[i].1),
            ),
            _ => {
                let (_, cmp, c, yes, no) = CfgSimplifyPass::extract_int_key_branch(term)?;
                Some(if CfgSimplifyPass::eval_const_cmp(value, c, cmp) {
                    yes
                } else {
                    no
                })
            }
        }
    }
}

impl CfgSimplifyPass {
    fn extract_int_key_branch(
        term: &JirTerminator,
    ) -> Option<(LocalId, JirCmp, i32, BlockId, BlockId)> {
        let JirTerminator::CondBranch {
            lhs,
            rhs,
            cmp,
            true_target,
            false_target,
        } = term
        else {
            return None;
        };
        match (lhs, rhs) {
            (JirExpr::Local(id, ty), JirExpr::ConstInt(c)) if ty.is_int_like() => {
                Some((*id, *cmp, *c, *true_target, *false_target))
            }
            (JirExpr::ConstInt(c), JirExpr::Local(id, ty)) if ty.is_int_like() => {
                let swapped = match cmp {
                    JirCmp::Eq => JirCmp::Eq,
                    JirCmp::Ne => JirCmp::Ne,
                    JirCmp::Lt => JirCmp::Gt,
                    JirCmp::Le => JirCmp::Ge,
                    JirCmp::Gt => JirCmp::Lt,
                    JirCmp::Ge => JirCmp::Le,
                    JirCmp::UnsignedLt => JirCmp::UnsignedGt,
                    JirCmp::UnsignedLe => JirCmp::UnsignedGe,
                    JirCmp::UnsignedGt => JirCmp::UnsignedLt,
                    JirCmp::UnsignedGe => JirCmp::UnsignedLe,
                };
                Some((*id, swapped, *c, *true_target, *false_target))
            }
            _ => None,
        }
    }

    pub(super) fn recognize_switches(method: &mut JirMethod) -> usize {
        let blocks = method.get_blocks();
        if blocks.len() < 3 {
            return 0;
        }
        let tree = Dispatch {
            by_id: blocks.iter().map(|b| (b.get_id(), b)).collect(),
            preds: Self::compute_pred_counts(blocks),
            handlers: method
                .get_exception_handlers()
                .iter()
                .map(JirExceptionHandler::get_handler_block)
                .collect(),
            protected: Self::build_try_signatures(method),
        };
        let mut updates = Vec::new();
        let mut consumed = HashSet::new();
        for (i, block) in blocks.iter().enumerate() {
            if consumed.contains(&block.get_id()) {
                continue;
            }
            let Some((key, ..)) = Self::extract_int_key_branch(block.get_terminator()) else {
                continue;
            };
            if let Some((term, internal)) = tree.recover(block.get_id(), key) {
                consumed.extend(internal);
                updates.push((i, term));
            }
        }
        let count = updates.len();
        for (i, term) in updates {
            method.get_blocks_mut()[i].set_terminator(term);
        }
        count
    }
}
