mod conversions;
mod counted_loops;
mod faults;
mod layout;
mod regions;
mod switches;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use g2b_svm::HeapGraphValue;
use serde::{Deserialize, Serialize};

use crate::jir::{BlockId, LocalId};
use crate::parallel::ParallelRunner;
use crate::{
    BinaryOp, InvokeKind, JavaType, JirBlock, JirClass, JirCmp, JirExceptionHandler, JirExpr,
    JirLoopInfo, JirMethod, JirStmt, JirTerminator, StaticInitValue,
};

type CatchClause = (BlockId, Option<String>);
type TrySignatures = HashMap<BlockId, Vec<CatchClause>>;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SimplifyStats {
    blocks_before: usize,
    blocks_after: usize,
    empty_blocks_threaded: usize,
    blocks_merged: usize,
    redundant_guards_removed: usize,
    trampolines_folded: usize,
    switches_recovered: usize,
    loops_detected: usize,
}

impl SimplifyStats {
    pub fn merge(&mut self, other: &SimplifyStats) {
        self.blocks_before += other.blocks_before;
        self.blocks_after += other.blocks_after;
        self.empty_blocks_threaded += other.empty_blocks_threaded;
        self.blocks_merged += other.blocks_merged;
        self.redundant_guards_removed += other.redundant_guards_removed;
        self.trampolines_folded += other.trampolines_folded;
        self.switches_recovered += other.switches_recovered;
        self.loops_detected += other.loops_detected;
    }

    pub fn get_blocks_before(&self) -> usize {
        self.blocks_before
    }

    pub fn get_blocks_after(&self) -> usize {
        self.blocks_after
    }

    pub fn get_empty_blocks_threaded(&self) -> usize {
        self.empty_blocks_threaded
    }

    pub fn get_blocks_merged(&self) -> usize {
        self.blocks_merged
    }

    pub fn get_redundant_guards_removed(&self) -> usize {
        self.redundant_guards_removed
    }

    pub fn get_trampolines_folded(&self) -> usize {
        self.trampolines_folded
    }

    pub fn get_switches_recovered(&self) -> usize {
        self.switches_recovered
    }

    pub fn get_loops_detected(&self) -> usize {
        self.loops_detected
    }
}

#[derive(Clone, Default)]
struct LocalBitSet {
    words: Vec<u64>,
}

impl LocalBitSet {
    fn with_capacity_bits(num_bits: usize) -> Self {
        Self {
            words: vec![0u64; num_bits.div_ceil(64)],
        }
    }

    fn insert(&mut self, id: LocalId) {
        let idx = (id.0 as usize) >> 6;
        if idx >= self.words.len() {
            self.words.resize(idx + 1, 0);
        }
        self.words[idx] |= 1u64 << ((id.0 as usize) & 63);
    }

    fn remove(&mut self, id: &LocalId) {
        let idx = (id.0 as usize) >> 6;
        if idx < self.words.len() {
            self.words[idx] &= !(1u64 << ((id.0 as usize) & 63));
        }
    }

    fn contains(&self, id: &LocalId) -> bool {
        let idx = (id.0 as usize) >> 6;
        idx < self.words.len() && (self.words[idx] & (1u64 << ((id.0 as usize) & 63))) != 0
    }

    fn intersect_with(&mut self, other: &LocalBitSet, extra_bit: Option<LocalId>) -> bool {
        let mut changed = false;
        let extra_word = extra_bit.map(|id| ((id.0 as usize) >> 6, 1u64 << ((id.0 as usize) & 63)));
        for (i, w) in self.words.iter_mut().enumerate() {
            let mut ow = other.words.get(i).copied().unwrap_or(0);
            if let Some((ew, emask)) = extra_word
                && ew == i
            {
                ow |= emask;
            }
            let next = *w & ow;
            if next != *w {
                *w = next;
                changed = true;
            }
        }
        changed
    }
}

#[derive(Default)]
struct SimplifyContext {
    trivial_inits: HashSet<String>,
    static_array_lengths: HashMap<(String, String), i32>,
    integer_cache_fields: HashSet<(String, String)>,
}

impl SimplifyContext {
    fn from_classes(classes: &[JirClass]) -> Self {
        let trivial_inits = CfgSimplifyPass::collect_trivial_inits(classes);
        let mut static_array_lengths: HashMap<(String, String), i32> = HashMap::new();
        let mut integer_cache_fields: HashSet<(String, String)> = HashSet::new();

        for cls in classes {
            let owner = cls.get_internal_name();
            for f in cls.get_fields() {
                if !f.is_static() || !f.get_name().starts_with("h_obj_") {
                    continue;
                }
                let Some(init) = f.get_init_value() else {
                    continue;
                };
                let arr_len = match init {
                    StaticInitValue::IntArray(v) => Some(v.len()),
                    StaticInitValue::ByteArray(v) => Some(v.len()),
                    StaticInitValue::Hydrated(HeapGraphValue::IntArray(v)) => Some(v.len()),
                    StaticInitValue::Hydrated(HeapGraphValue::LongArray(v)) => Some(v.len()),
                    StaticInitValue::Hydrated(HeapGraphValue::ByteArray(v)) => Some(v.len()),
                    StaticInitValue::Hydrated(HeapGraphValue::DoubleArray(v)) => Some(v.len()),
                    StaticInitValue::Hydrated(HeapGraphValue::ObjectArray {
                        elem_class,
                        elements,
                    }) => {
                        if (elem_class == "java.lang.Integer"
                            || elem_class == "java/lang/Integer")
                            && elements.len() == 256
                            && elements
                                .iter()
                                .enumerate()
                                .all(|(i, e)| matches!(e, HeapGraphValue::BoxedInt(v) if *v == (i as i32) - 128))
                        {
                            integer_cache_fields.insert((owner.to_string(), f.get_name().to_string()));
                        }
                        Some(elements.len())
                    }
                    _ => None,
                };
                if let Some(len) = arr_len
                    && let Ok(len_i32) = i32::try_from(len)
                {
                    static_array_lengths
                        .insert((owner.to_string(), f.get_name().to_string()), len_i32);
                }
            }
        }

        Self {
            trivial_inits,
            static_array_lengths,
            integer_cache_fields,
        }
    }
}

pub struct CfgSimplifyPass;

impl CfgSimplifyPass {
    pub fn run(classes: &mut [JirClass]) -> SimplifyStats {
        Self::run_internal(classes, None)
    }

    /// Finalize exception regions after stackification, when the lowered
    /// expressions and the set of implicit traps are known.
    pub fn run_for_emission(classes: &mut [JirClass], jdk: &crate::JdkSymbols) -> SimplifyStats {
        Self::run_internal(classes, Some(jdk))
    }

    fn run_internal(classes: &mut [JirClass], jdk: Option<&crate::JdkSymbols>) -> SimplifyStats {
        let ctx = SimplifyContext::from_classes(classes);
        let methods: Vec<&mut JirMethod> = classes
            .iter_mut()
            .flat_map(|cls| cls.get_methods_mut().iter_mut())
            .collect();
        let per_method = ParallelRunner::par_for_each_mut_lpt(
            methods,
            |m| m.get_blocks().len(),
            |m| Self::simplify_method_with_context(m, &ctx, jdk),
        );
        let mut total = SimplifyStats::default();
        for s in &per_method {
            total.merge(s);
        }
        total
    }

    pub fn simplify_method(method: &mut JirMethod) -> SimplifyStats {
        let empty = SimplifyContext::default();
        Self::simplify_method_with_context(method, &empty, None)
    }

    fn collect_trivial_inits(classes: &[JirClass]) -> HashSet<String> {
        let mut out = HashSet::new();
        for cls in classes {
            if cls.get_super_name() != "java/lang/Object" {
                continue;
            }
            if cls.get_methods().iter().any(|m| m.get_name() == "<clinit>") {
                continue;
            }
            let init_method = cls
                .get_methods()
                .iter()
                .find(|m| m.get_name() == "<init>" && m.get_signature().get_descriptor() == "()V");
            let is_trivial = match init_method {
                None => true,
                Some(m) => {
                    let blks = m.get_blocks();
                    blks.len() == 1
                        && matches!(blks[0].get_terminator(), JirTerminator::Return(None))
                        && blks[0].get_stmts().iter().all(|stmt| match stmt {
                            JirStmt::Invoke {
                                kind: InvokeKind::Special,
                                owner,
                                name,
                                desc,
                                args,
                                ..
                            } => {
                                owner == "java/lang/Object"
                                    && name == "<init>"
                                    && desc == "()V"
                                    && matches!(args.as_slice(), [JirExpr::Local(LocalId(0), _)])
                            }
                            JirStmt::StoreField { object, value, .. } => {
                                matches!(object, JirExpr::Local(LocalId(0), _))
                                    && Self::is_side_effect_and_trap_free_expr(value)
                            }
                            _ => false,
                        })
                }
            };
            if is_trivial {
                out.insert(cls.get_internal_name().to_string());
            }
        }
        out
    }

    fn simplify_method_with_context(
        method: &mut JirMethod,
        ctx: &SimplifyContext,
        jdk: Option<&crate::JdkSymbols>,
    ) -> SimplifyStats {
        let mut stats = SimplifyStats::default();
        if method.get_blocks().is_empty() {
            return stats;
        }
        stats.blocks_before = method.get_blocks().len();

        Self::remove_self_assigns(method);

        for _ in 0..16 {
            let mut changed = false;
            changed |= Self::fold_constant_and_same_target_branches(method);
            let threaded = Self::thread_empty_blocks(method);
            if threaded > 0 {
                stats.empty_blocks_threaded += threaded;
                changed = true;
            }
            if Self::fold_boxed_integer_cache(method, ctx) > 0 {
                changed = true;
            }
            let guards = Self::eliminate_redundant_guards(method, ctx);
            if guards > 0 {
                stats.redundant_guards_removed += guards;
                changed = true;
            }
            if Self::eliminate_dead_array_lengths(method) > 0 {
                changed = true;
            }
            if Self::fold_try_guarded_checkcasts(method) > 0 {
                changed = true;
            }
            if Self::recover_typed_exception_handlers(method) {
                changed = true;
            }
            if Self::prune_noop_rethrow_handlers(method) {
                changed = true;
            }
            if Self::bridge_typed_try_gaps(method) {
                changed = true;
            }
            if Self::extend_try_over_trap_free_post_region(method) {
                changed = true;
            }
            let folded = Self::fold_trampolines(method);
            if folded > 0 {
                stats.trampolines_folded += folded;
                changed = true;
            }
            if Self::fold_switch_bounds_guards(method) > 0 {
                changed = true;
            }
            let merged = Self::merge_single_pred_blocks(method);
            if merged > 0 {
                stats.blocks_merged += merged;
                changed = true;
            }
            if Self::deduplicate_identical_blocks(method) > 0 {
                changed = true;
            }
            if Self::merge_common_tails(method) > 0 {
                changed = true;
            }
            Self::prune_unreachable_blocks(method);
            if !changed {
                break;
            }
        }

        let switches = Self::recognize_switches(method);
        if switches > 0 {
            stats.switches_recovered += switches;
            Self::prune_unreachable_blocks(method);
            let threaded = Self::thread_empty_blocks(method);
            stats.empty_blocks_threaded += threaded;
            let merged = Self::merge_single_pred_blocks(method);
            stats.blocks_merged += merged;
            Self::prune_unreachable_blocks(method);
        }

        if Self::unmerge_switch_case_tails(method) > 0 {
            Self::prune_unreachable_blocks(method);
            let threaded = Self::thread_empty_blocks(method);
            stats.empty_blocks_threaded += threaded;
            let merged = Self::merge_single_pred_blocks(method);
            stats.blocks_merged += merged;
            Self::prune_unreachable_blocks(method);
        }

        Self::separate_handler_entries(method);
        if let Some(jdk) = jdk {
            if Self::factor_diamond_assignments(method) {
                stats.empty_blocks_threaded += Self::thread_empty_blocks(method);
                Self::prune_unreachable_blocks(method);
            }
            Self::connect_try_regions(method, jdk);
            if Self::fold_try_guarded_checkcasts(method) != 0 {
                Self::prune_unreachable_blocks(method);
                Self::merge_single_pred_blocks(method);
            }
            Self::inline_throw_temps(method, jdk);
            Self::restore_guard_throws(method, jdk);
            Self::unshare_handler_tails(method);
        }
        Self::split_shared_throw_blocks(method, jdk.is_some());
        if let Some(jdk) = jdk {
            Self::keep_disjoint_guards(method, jdk);
            Self::include_try_decisions(method, jdk);
        }

        let loops_count = Self::structure_and_detect_loops(method, jdk.is_some());
        stats.loops_detected = loops_count;
        stats.blocks_after = method.get_blocks().len();
        stats
    }

    fn remove_self_assigns(method: &mut JirMethod) {
        for blk in method.get_blocks_mut() {
            blk.get_stmts_mut().retain(|stmt| {
                !matches!(
                    stmt,
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::Local(src, _),
                    } if dst == src
                )
            });
        }
    }

    fn fold_constant_and_same_target_branches(method: &mut JirMethod) -> bool {
        let mut changed = false;
        for blk in method.get_blocks_mut() {
            let mut local_consts: HashMap<LocalId, i32> = HashMap::new();
            let mut local_new_objs: HashMap<LocalId, String> = HashMap::new();
            for stmt in blk.get_stmts() {
                match stmt {
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::ConstInt(v),
                    } => {
                        local_consts.insert(*dst, *v);
                        local_new_objs.remove(dst);
                    }
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::NewObject(cls),
                    } => {
                        local_new_objs.insert(*dst, cls.clone());
                        local_consts.remove(dst);
                    }
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::Local(src, _),
                    } => {
                        if let Some(&v) = local_consts.get(src) {
                            local_consts.insert(*dst, v);
                        } else {
                            local_consts.remove(dst);
                        }
                        if let Some(c) = local_new_objs.get(src).cloned() {
                            local_new_objs.insert(*dst, c);
                        } else {
                            local_new_objs.remove(dst);
                        }
                    }
                    JirStmt::Assign { dst, .. }
                    | JirStmt::StringConcat { dst, .. }
                    | JirStmt::Invoke { dst: Some(dst), .. }
                    | JirStmt::NewInstance { dst: Some(dst), .. } => {
                        local_consts.remove(dst);
                        local_new_objs.remove(dst);
                    }
                    _ => {}
                }
            }

            let replacement = match blk.get_terminator() {
                JirTerminator::CondBranch {
                    lhs,
                    rhs,
                    cmp,
                    true_target,
                    false_target,
                } => {
                    if true_target == false_target {
                        Some(JirTerminator::Goto(*true_target))
                    } else {
                        let lv = Self::resolve_const_int(lhs, &local_consts, &local_new_objs);
                        let rv = Self::resolve_const_int(rhs, &local_consts, &local_new_objs);
                        if let (Some(a), Some(b)) = (lv, rv) {
                            let taken = Self::eval_const_cmp(a, b, *cmp);
                            Some(JirTerminator::Goto(if taken {
                                *true_target
                            } else {
                                *false_target
                            }))
                        } else {
                            None
                        }
                    }
                }
                _ => None,
            };

            if let Some(new_term) = replacement {
                blk.set_terminator(new_term);
                changed = true;
            }
        }
        changed
    }

    fn resolve_const_int(
        expr: &JirExpr,
        local_consts: &HashMap<LocalId, i32>,
        local_new_objs: &HashMap<LocalId, String>,
    ) -> Option<i32> {
        match expr {
            JirExpr::ConstInt(v) => Some(*v),
            JirExpr::Local(id, ty) if ty.is_int_like() => local_consts.get(id).copied(),
            JirExpr::InstanceOf {
                expr: inner,
                class_name,
            } => {
                if let JirExpr::Local(id, _) = inner.as_ref()
                    && let Some(concrete) = local_new_objs.get(id)
                {
                    if concrete == class_name {
                        return Some(1);
                    }
                    if concrete == "java/lang/NullPointerException"
                        && !Self::class_may_match_npe(class_name)
                    {
                        return Some(0);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn class_may_match_npe(class_name: &str) -> bool {
        matches!(
            class_name,
            "java/lang/NullPointerException"
                | "java/lang/RuntimeException"
                | "java/lang/Exception"
                | "java/lang/Throwable"
                | "java/lang/Object"
                | "java/io/Serializable"
        )
    }

    fn eval_const_cmp(a: i32, b: i32, cmp: JirCmp) -> bool {
        match cmp {
            JirCmp::Eq => a == b,
            JirCmp::Ne => a != b,
            JirCmp::Lt => a < b,
            JirCmp::Le => a <= b,
            JirCmp::Gt => a > b,
            JirCmp::Ge => a >= b,
            JirCmp::UnsignedLt => (a as u32) < (b as u32),
            JirCmp::UnsignedLe => (a as u32) <= (b as u32),
            JirCmp::UnsignedGt => (a as u32) > (b as u32),
            JirCmp::UnsignedGe => (a as u32) >= (b as u32),
        }
    }

    fn thread_empty_blocks(method: &mut JirMethod) -> usize {
        let entry_id = method.get_blocks()[0].get_id();
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();

        let mut direct_goto: HashMap<BlockId, BlockId> = HashMap::new();
        for blk in method.get_blocks() {
            let id = blk.get_id();
            if id == entry_id || handler_targets.contains(&id) {
                continue;
            }
            if blk.get_stmts().is_empty()
                && let JirTerminator::Goto(target) = blk.get_terminator()
                && *target != id
            {
                direct_goto.insert(id, *target);
            }
        }
        if direct_goto.is_empty() {
            return 0;
        }

        let mut resolved: HashMap<BlockId, BlockId> = HashMap::new();
        for &start in direct_goto.keys() {
            let mut cur = start;
            let mut seen = HashSet::new();
            seen.insert(cur);
            while let Some(&next) = direct_goto.get(&cur) {
                if !seen.insert(next) {
                    break;
                }
                cur = next;
            }
            if cur != start {
                resolved.insert(start, cur);
            }
        }

        let mut threaded_count = 0usize;
        for blk in method.get_blocks_mut() {
            let mut term = blk.get_terminator().clone();
            let modified = Self::remap_terminator_targets(&mut term, &resolved);
            if modified {
                blk.set_terminator(term);
                threaded_count += 1;
            }
        }

        method
            .get_exception_handlers_mut()
            .retain(|h| !direct_goto.contains_key(&h.get_try_block()));

        threaded_count
    }

    fn class_may_match_cce(cls: &str) -> bool {
        matches!(
            cls,
            "java/lang/Throwable"
                | "java/lang/Exception"
                | "java/lang/RuntimeException"
                | "java/lang/ClassCastException"
                | "java/lang/Object"
        )
    }

    fn fold_try_guarded_checkcasts(method: &mut JirMethod) -> usize {
        let blocks = method.get_blocks();
        if blocks.len() < 4 || method.get_exception_handlers().is_empty() {
            return 0;
        }
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let try_sigs = Self::build_try_signatures(method);

        let mut rewrites: Vec<(usize, LocalId, LocalId, JavaType, String, JavaType, BlockId)> =
            Vec::new();

        for (bi, blk) in blocks.iter().enumerate() {
            let Some(handlers) = try_sigs.get(&blk.get_id()) else {
                continue;
            };
            let Some((h_bid, _)) = handlers
                .iter()
                .find(|(_, ct)| ct.as_deref().is_none_or(Self::class_may_match_cce))
            else {
                continue;
            };
            let Some(&h_idx) = id_to_idx.get(h_bid) else {
                continue;
            };

            let JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } = blk.get_terminator()
            else {
                continue;
            };
            let (checked_loc, checked_ty, null_target, non_null_target) = match (lhs, rhs, cmp) {
                (JirExpr::Local(id, ty), JirExpr::ConstNull, JirCmp::Eq)
                | (JirExpr::ConstNull, JirExpr::Local(id, ty), JirCmp::Eq) => {
                    (*id, ty.clone(), *true_target, *false_target)
                }
                (JirExpr::Local(id, ty), JirExpr::ConstNull, JirCmp::Ne)
                | (JirExpr::ConstNull, JirExpr::Local(id, ty), JirCmp::Ne) => {
                    (*id, ty.clone(), *false_target, *true_target)
                }
                _ => continue,
            };

            let Some(&null_idx) = id_to_idx.get(&null_target) else {
                continue;
            };
            let Some(&inst_idx) = id_to_idx.get(&non_null_target) else {
                continue;
            };
            let null_blk = &blocks[null_idx];
            if null_blk.get_exception_catch_local().is_some() {
                continue;
            }
            let (null_dst, merge_target) = match (null_blk.get_stmts(), null_blk.get_terminator()) {
                (
                    [
                        JirStmt::Assign {
                            dst,
                            expr: JirExpr::ConstNull,
                        },
                    ],
                    JirTerminator::Goto(m),
                ) => (*dst, *m),
                _ => continue,
            };

            let inst_blk = &blocks[inst_idx];
            if !inst_blk.get_stmts().is_empty() || inst_blk.get_exception_catch_local().is_some() {
                continue;
            }
            let JirTerminator::CondBranch {
                lhs: ilhs,
                rhs: irhs,
                cmp: icmp,
                true_target: it,
                false_target: if_,
            } = inst_blk.get_terminator()
            else {
                continue;
            };
            let (inst_cls, cast_target, fail_target) = match (ilhs, irhs, icmp) {
                (JirExpr::InstanceOf { expr, class_name }, JirExpr::ConstInt(1), JirCmp::Ne)
                | (JirExpr::InstanceOf { expr, class_name }, JirExpr::ConstInt(0), JirCmp::Eq)
                    if matches!(expr.as_ref(), JirExpr::Local(id, _) if *id == checked_loc) =>
                {
                    (class_name.clone(), *if_, *it)
                }
                (JirExpr::InstanceOf { expr, class_name }, JirExpr::ConstInt(1), JirCmp::Eq)
                | (JirExpr::InstanceOf { expr, class_name }, JirExpr::ConstInt(0), JirCmp::Ne)
                    if matches!(expr.as_ref(), JirExpr::Local(id, _) if *id == checked_loc) =>
                {
                    (class_name.clone(), *it, *if_)
                }
                _ => continue,
            };

            let Some(&cast_idx) = id_to_idx.get(&cast_target) else {
                continue;
            };
            let Some(&fail_idx) = id_to_idx.get(&fail_target) else {
                continue;
            };
            let cast_blk = &blocks[cast_idx];
            if cast_blk.get_exception_catch_local().is_some() {
                continue;
            }
            let cast_java_type = match (cast_blk.get_stmts(), cast_blk.get_terminator()) {
                (
                    [
                        JirStmt::Assign {
                            dst,
                            expr:
                                JirExpr::CheckCast {
                                    expr,
                                    class_name,
                                    java_type,
                                },
                        },
                    ],
                    JirTerminator::Goto(m),
                ) if *dst == null_dst
                    && *m == merge_target
                    && *class_name == inst_cls
                    && matches!(expr.as_ref(), JirExpr::Local(id, _) if *id == checked_loc) =>
                {
                    java_type.clone()
                }
                _ => continue,
            };

            let fail_blk = &blocks[fail_idx];
            let h_blk = &blocks[h_idx];
            let fail_matches_handler = (fail_blk.get_stmts() == h_blk.get_stmts()
                && fail_blk.get_terminator() == h_blk.get_terminator())
                || (!try_sigs.contains_key(&fail_target)
                    && try_sigs.get(&non_null_target) == Some(handlers)
                    && try_sigs.get(&cast_target) == Some(handlers)
                    && Self::forwards_cast_failure(method, fail_idx, h_idx))
                || (fail_target == merge_target && {
                    if let (
                        [
                            JirStmt::Assign {
                                dst: h_dst,
                                expr: h_expr,
                            },
                        ],
                        JirTerminator::Goto(hm),
                    ) = (h_blk.get_stmts(), h_blk.get_terminator())
                    {
                        *h_dst == null_dst
                            && *hm == merge_target
                            && matches!(
                                h_expr,
                                JirExpr::ConstInt(_)
                                    | JirExpr::ConstLong(_)
                                    | JirExpr::ConstFloat(_)
                                    | JirExpr::ConstDouble(_)
                                    | JirExpr::ConstNull
                                    | JirExpr::ConstString(_)
                                    | JirExpr::ConstClass(_)
                            )
                            && !blk
                                .get_stmts()
                                .iter()
                                .any(|s| s.defined_local() == Some(null_dst))
                            && {
                                let preds_of_blk: Vec<&JirBlock> = blocks
                                    .iter()
                                    .filter(|pb| {
                                        pb.get_terminator().targets().contains(&blk.get_id())
                                    })
                                    .collect();
                                !preds_of_blk.is_empty()
                                    && preds_of_blk.iter().all(|pb| {
                                        let mut last_val: Option<&JirExpr> = None;
                                        for st in pb.get_stmts() {
                                            if let JirStmt::Assign { dst, expr } = st {
                                                if *dst == null_dst {
                                                    last_val = Some(expr);
                                                }
                                            } else if st.defined_local() == Some(null_dst) {
                                                last_val = None;
                                            }
                                        }
                                        last_val == Some(h_expr)
                                    })
                            }
                    } else {
                        false
                    }
                });
            if !fail_matches_handler {
                continue;
            }

            rewrites.push((
                bi,
                null_dst,
                checked_loc,
                checked_ty,
                inst_cls,
                cast_java_type,
                merge_target,
            ));
        }

        let count = rewrites.len();
        for (bi, dst, src_loc, src_ty, cls, java_type, merge_target) in rewrites {
            let blk = &mut method.get_blocks_mut()[bi];
            blk.get_stmts_mut().push(JirStmt::Assign {
                dst,
                expr: JirExpr::CheckCast {
                    expr: Box::new(JirExpr::Local(src_loc, src_ty)),
                    class_name: cls,
                    java_type,
                },
            });
            blk.set_terminator(JirTerminator::Goto(merge_target));
        }
        count
    }

    fn eliminate_redundant_guards(method: &mut JirMethod, ctx: &SimplifyContext) -> usize {
        let blocks = method.get_blocks();
        let has_candidate = blocks.iter().any(|blk| {
            if let JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } = blk.get_terminator()
            {
                Self::match_null_guard(lhs, rhs, *cmp, *true_target, *false_target).is_some()
                    || Self::match_unsigned_bounds_guard(
                        lhs,
                        rhs,
                        *cmp,
                        *true_target,
                        *false_target,
                    )
                    .is_some()
                    || Self::match_inline_len_bounds_guard(
                        lhs,
                        rhs,
                        *cmp,
                        *true_target,
                        *false_target,
                    )
                    .is_some()
                    || Self::match_const_unsigned_bounds_guard(
                        lhs,
                        rhs,
                        *cmp,
                        *true_target,
                        *false_target,
                    )
                    .is_some()
                    || Self::match_neg_array_size_guard(lhs, rhs, *cmp, *true_target, *false_target)
                        .is_some()
                    || Self::match_same_type_instanceof_branch(
                        lhs,
                        rhs,
                        *cmp,
                        *true_target,
                        *false_target,
                    )
                    .is_some()
            } else {
                false
            }
        });
        if !has_candidate {
            return 0;
        }

        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let try_sigs = Self::build_try_signatures(method);
        let this_local = if !method.get_signature().is_static() {
            method
                .get_locals()
                .iter()
                .find(|l| l.is_param() && l.get_id() == LocalId(0))
                .map(|l| l.get_id())
        } else {
            None
        };
        let num_locals = method
            .get_locals()
            .iter()
            .map(|l| l.get_id().0 as usize + 1)
            .max()
            .unwrap_or(0);
        let (non_null_out, array_len_out) =
            Self::analyze_null_and_lengths(method, &id_to_idx, this_local, num_locals);

        let mut replacements: Vec<(usize, BlockId)> = Vec::new();

        for (bi, blk) in blocks.iter().enumerate() {
            let JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } = blk.get_terminator()
            else {
                continue;
            };

            let b_sig = try_sigs.get(&blk.get_id());

            if let Some((checked_loc, throw_target, pass_target)) =
                Self::match_null_guard(lhs, rhs, *cmp, *true_target, *false_target)
            {
                if non_null_out[bi].contains(&checked_loc) {
                    replacements.push((bi, pass_target));
                    continue;
                }
                let Some(&throw_idx) = id_to_idx.get(&throw_target) else {
                    continue;
                };
                let Some(&pass_idx) = id_to_idx.get(&pass_target) else {
                    continue;
                };
                let is_direct_npe = Self::is_pure_throw_block(
                    &blocks[throw_idx],
                    &["java/lang/NullPointerException"],
                );
                let npe_handler_jump = if is_direct_npe {
                    None
                } else {
                    Self::match_npe_jump_to_handler(&blocks[throw_idx], blocks, &id_to_idx)
                };
                if !is_direct_npe && npe_handler_jump.is_none() {
                    continue;
                }
                let immediate_deref = if let Some((h_bid, ex_loc)) = npe_handler_jump {
                    Self::immediately_dereferences(
                        pass_idx,
                        checked_loc,
                        &non_null_out[bi],
                        blocks,
                        &id_to_idx,
                        &try_sigs,
                        None,
                        Some((h_bid, ex_loc)),
                        &ctx.trivial_inits,
                    )
                } else {
                    Self::immediately_dereferences(
                        pass_idx,
                        checked_loc,
                        &non_null_out[bi],
                        blocks,
                        &id_to_idx,
                        &try_sigs,
                        Some(b_sig),
                        None,
                        &ctx.trivial_inits,
                    )
                };
                if immediate_deref {
                    replacements.push((bi, pass_target));
                    continue;
                }
            }

            if let Some((checked_loc, match_target)) =
                Self::match_same_type_instanceof_branch(lhs, rhs, *cmp, *true_target, *false_target)
                && non_null_out[bi].contains(&checked_loc)
            {
                replacements.push((bi, match_target));
                continue;
            }

            if let Some((len_loc, idx_loc, throw_target, pass_target)) =
                Self::match_unsigned_bounds_guard(lhs, rhs, *cmp, *true_target, *false_target)
                && let (Some(&throw_idx), Some(&pass_idx)) =
                    (id_to_idx.get(&throw_target), id_to_idx.get(&pass_target))
                && b_sig == try_sigs.get(&pass_target)
                && Self::is_pure_throw_block(
                    &blocks[throw_idx],
                    &[
                        "java/lang/IndexOutOfBoundsException",
                        "java/lang/ArrayIndexOutOfBoundsException",
                    ],
                )
                && let Some(&arr_loc) = array_len_out[bi].get(&len_loc)
                && Self::immediately_indexes_array(&blocks[pass_idx], arr_loc, idx_loc)
            {
                replacements.push((bi, pass_target));
                continue;
            }

            if let Some((arr_loc, idx_loc, throw_target, pass_target)) =
                Self::match_inline_len_bounds_guard(lhs, rhs, *cmp, *true_target, *false_target)
                && let (Some(&throw_idx), Some(&pass_idx)) =
                    (id_to_idx.get(&throw_target), id_to_idx.get(&pass_target))
                && b_sig == try_sigs.get(&pass_target)
                && Self::is_pure_throw_block(
                    &blocks[throw_idx],
                    &[
                        "java/lang/IndexOutOfBoundsException",
                        "java/lang/ArrayIndexOutOfBoundsException",
                    ],
                )
                && Self::immediately_indexes_array(&blocks[pass_idx], arr_loc, idx_loc)
            {
                replacements.push((bi, pass_target));
                continue;
            }

            if let Some((idx_loc, bound_len, throw_target, pass_target)) =
                Self::match_const_unsigned_bounds_guard(lhs, rhs, *cmp, *true_target, *false_target)
                && let (Some(&throw_idx), Some(&pass_idx)) =
                    (id_to_idx.get(&throw_target), id_to_idx.get(&pass_target))
                && b_sig == try_sigs.get(&pass_target)
                && Self::is_pure_throw_block(
                    &blocks[throw_idx],
                    &[
                        "java/lang/IndexOutOfBoundsException",
                        "java/lang/ArrayIndexOutOfBoundsException",
                    ],
                )
                && Self::immediately_indexes_static_array(
                    &blocks[pass_idx],
                    idx_loc,
                    bound_len,
                    &ctx.static_array_lengths,
                )
            {
                replacements.push((bi, pass_target));
                continue;
            }

            if let Some((len_loc, throw_target, pass_target)) =
                Self::match_neg_array_size_guard(lhs, rhs, *cmp, *true_target, *false_target)
                && let (Some(&throw_idx), Some(&pass_idx)) =
                    (id_to_idx.get(&throw_target), id_to_idx.get(&pass_target))
                && b_sig == try_sigs.get(&pass_target)
                && Self::is_pure_throw_block(
                    &blocks[throw_idx],
                    &["java/lang/NegativeArraySizeException"],
                )
                && Self::immediately_allocates_array(&blocks[pass_idx], len_loc)
            {
                replacements.push((bi, pass_target));
                continue;
            }
        }

        let count = replacements.len();
        for (bi, pass_target) in replacements {
            method.get_blocks_mut()[bi].set_terminator(JirTerminator::Goto(pass_target));
        }
        count
    }

    fn analyze_null_and_lengths(
        method: &JirMethod,
        id_to_idx: &HashMap<BlockId, usize>,
        this_local: Option<LocalId>,
        num_locals: usize,
    ) -> (Vec<LocalBitSet>, Vec<HashMap<LocalId, LocalId>>) {
        let blocks = method.get_blocks();
        let n = blocks.len();
        if n == 0 {
            return (vec![], vec![]);
        }
        let mut nn_in: Vec<Option<LocalBitSet>> = vec![None; n];
        let mut nn_out: Vec<LocalBitSet> = vec![LocalBitSet::default(); n];
        let mut len_in: Vec<Option<HashMap<LocalId, LocalId>>> = vec![None; n];
        let mut len_out: Vec<HashMap<LocalId, LocalId>> = vec![HashMap::new(); n];

        let mut succs_by_idx: Vec<Vec<(usize, BlockId)>> = vec![Vec::new(); n];
        for (bi, blk) in blocks.iter().enumerate() {
            for succ_id in blk.get_terminator().targets() {
                if let Some(&si) = id_to_idx.get(&succ_id) {
                    succs_by_idx[bi].push((si, succ_id));
                }
            }
        }
        // A handler can leave a protected block before any assignment in
        // it completes. Start handlers with no facts, then let their normal
        // edges participate in intersections at shared cleanup blocks.
        let mut dirty = vec![false; n];
        let mut visited_rpo = vec![false; n];
        let mut rpo = Vec::with_capacity(n);
        let handlers = method
            .get_exception_handlers()
            .iter()
            .filter_map(|h| id_to_idx.get(&h.get_handler_block()).copied());
        for root in std::iter::once(0).chain(handlers) {
            if dirty[root] {
                continue;
            }
            let mut init_nn = LocalBitSet::with_capacity_bits(num_locals);
            if root == 0
                && let Some(tid) = this_local
            {
                init_nn.insert(tid);
            }
            nn_in[root] = Some(init_nn);
            len_in[root] = Some(HashMap::new());
            dirty[root] = true;
            if visited_rpo[root] {
                continue;
            }
            let mut stack: Vec<(usize, usize)> = vec![(root, 0)];
            visited_rpo[root] = true;
            while let Some((u, ci)) = stack.pop() {
                if ci < succs_by_idx[u].len() {
                    stack.push((u, ci + 1));
                    let v = succs_by_idx[u][ci].0;
                    if !visited_rpo[v] {
                        visited_rpo[v] = true;
                        stack.push((v, 0));
                    }
                } else {
                    rpo.push(u);
                }
            }
        }
        rpo.reverse();

        // Facts only disappear at a join. A late back edge can invalidate
        // a guard even after many passes through nested loops.
        loop {
            let mut any_dirty = false;
            for &bi in &rpo {
                if !dirty[bi] {
                    continue;
                }
                dirty[bi] = false;
                let blk = &blocks[bi];
                let (Some(mut nn), Some(mut lens)) = (nn_in[bi].clone(), len_in[bi].clone()) else {
                    continue;
                };
                for stmt in blk.get_stmts() {
                    match stmt {
                        JirStmt::Assign { dst, expr } => {
                            Self::collect_derefed_locals_in_expr(expr, &mut nn);
                            if !lens.is_empty() {
                                lens.retain(|k, v| *k != *dst && *v != *dst);
                            }
                            match expr {
                                JirExpr::ArrayLength(arr) => {
                                    if let JirExpr::Local(aid, _) = arr.as_ref() {
                                        lens.insert(*dst, *aid);
                                        nn.insert(*aid);
                                    }
                                    nn.remove(dst);
                                }
                                JirExpr::Local(src, _) => {
                                    if nn.contains(src) {
                                        nn.insert(*dst);
                                    } else {
                                        nn.remove(dst);
                                    }
                                    if let Some(&arr_id) = lens.get(src) {
                                        lens.insert(*dst, arr_id);
                                    }
                                }
                                JirExpr::NewObject(_)
                                | JirExpr::NewArray { .. }
                                | JirExpr::ConstString(_)
                                | JirExpr::ConstClass(_)
                                | JirExpr::StringUtf16Bytes(_)
                                | JirExpr::InvokeDynamicLambda { .. } => {
                                    nn.insert(*dst);
                                }
                                JirExpr::LoadStatic { owner, name, .. }
                                    if owner == "java/lang/System"
                                        && (name == "out" || name == "err") =>
                                {
                                    nn.insert(*dst);
                                }
                                _ => {
                                    nn.remove(dst);
                                }
                            }
                        }
                        JirStmt::StoreField { object, value, .. } => {
                            if let JirExpr::Local(id, _) = object {
                                nn.insert(*id);
                            }
                            Self::collect_derefed_locals_in_expr(object, &mut nn);
                            Self::collect_derefed_locals_in_expr(value, &mut nn);
                        }
                        JirStmt::StoreArray {
                            array,
                            index,
                            value,
                            ..
                        } => {
                            if let JirExpr::Local(id, _) = array {
                                nn.insert(*id);
                            }
                            Self::collect_derefed_locals_in_expr(array, &mut nn);
                            Self::collect_derefed_locals_in_expr(index, &mut nn);
                            Self::collect_derefed_locals_in_expr(value, &mut nn);
                        }
                        JirStmt::StringConcat { dst, args, .. } => {
                            for a in args {
                                Self::collect_derefed_locals_in_expr(a, &mut nn);
                            }
                            if !lens.is_empty() {
                                lens.retain(|k, v| *k != *dst && *v != *dst);
                            }
                            nn.insert(*dst);
                        }
                        JirStmt::NewInstance { dst, args, .. } => {
                            for a in args {
                                Self::collect_derefed_locals_in_expr(a, &mut nn);
                            }
                            if let Some(d) = dst {
                                if !lens.is_empty() {
                                    lens.retain(|k, v| *k != *d && *v != *d);
                                }
                                nn.insert(*d);
                            }
                        }
                        JirStmt::Invoke {
                            dst, kind, args, ..
                        } => {
                            if matches!(
                                kind,
                                InvokeKind::Virtual | InvokeKind::Interface | InvokeKind::Special
                            ) && let Some(JirExpr::Local(id, _)) = args.first()
                            {
                                nn.insert(*id);
                            }
                            for a in args {
                                Self::collect_derefed_locals_in_expr(a, &mut nn);
                            }
                            if let Some(d) = dst {
                                if !lens.is_empty() {
                                    lens.retain(|k, v| *k != *d && *v != *d);
                                }
                                nn.remove(d);
                            }
                        }
                        _ => {}
                    }
                }

                let null_pass = if let JirTerminator::CondBranch {
                    lhs,
                    rhs,
                    cmp,
                    true_target,
                    false_target,
                } = blk.get_terminator()
                {
                    Self::match_null_guard(lhs, rhs, *cmp, *true_target, *false_target)
                        .filter(|_| true_target != false_target)
                        .map(|(checked, _, pass_t)| (checked, pass_t))
                } else {
                    None
                };

                for &(si, succ_id) in &succs_by_idx[bi] {
                    let extra_nn = null_pass
                        .and_then(|(checked, pass_t)| (succ_id == pass_t).then_some(checked));
                    match &mut nn_in[si] {
                        None => {
                            let mut init = nn.clone();
                            if let Some(c) = extra_nn {
                                init.insert(c);
                            }
                            nn_in[si] = Some(init);
                            dirty[si] = true;
                            any_dirty = true;
                        }
                        Some(existing) => {
                            if existing.intersect_with(&nn, extra_nn) {
                                dirty[si] = true;
                                any_dirty = true;
                            }
                        }
                    }
                    match &mut len_in[si] {
                        None => {
                            len_in[si] = Some(lens.clone());
                            dirty[si] = true;
                            any_dirty = true;
                        }
                        Some(existing) => {
                            if !existing.is_empty() {
                                let before = existing.len();
                                if lens.is_empty() {
                                    existing.clear();
                                } else {
                                    existing.retain(|k, v| lens.get(k) == Some(v));
                                }
                                if existing.len() != before {
                                    dirty[si] = true;
                                    any_dirty = true;
                                }
                            }
                        }
                    }
                }
                nn_out[bi] = nn;
                len_out[bi] = lens;
            }
            if !any_dirty {
                break;
            }
        }

        (nn_out, len_out)
    }

    fn match_null_guard(
        lhs: &JirExpr,
        rhs: &JirExpr,
        cmp: JirCmp,
        true_target: BlockId,
        false_target: BlockId,
    ) -> Option<(LocalId, BlockId, BlockId)> {
        let loc = match (lhs, rhs) {
            (JirExpr::Local(id, ty), JirExpr::ConstNull) if ty.is_reference() => *id,
            (JirExpr::ConstNull, JirExpr::Local(id, ty)) if ty.is_reference() => *id,
            _ => return None,
        };
        match cmp {
            JirCmp::Eq => Some((loc, true_target, false_target)),
            JirCmp::Ne => Some((loc, false_target, true_target)),
            _ => None,
        }
    }

    fn match_unsigned_bounds_guard(
        lhs: &JirExpr,
        rhs: &JirExpr,
        cmp: JirCmp,
        true_target: BlockId,
        false_target: BlockId,
    ) -> Option<(LocalId, LocalId, BlockId, BlockId)> {
        let (JirExpr::Local(l_id, l_ty), JirExpr::Local(r_id, r_ty)) = (lhs, rhs) else {
            return None;
        };
        if !l_ty.is_int_like() || !r_ty.is_int_like() {
            return None;
        }
        match cmp {
            JirCmp::UnsignedLe => Some((*l_id, *r_id, true_target, false_target)),
            JirCmp::UnsignedGt => Some((*l_id, *r_id, false_target, true_target)),
            JirCmp::UnsignedGe => Some((*r_id, *l_id, true_target, false_target)),
            JirCmp::UnsignedLt => Some((*r_id, *l_id, false_target, true_target)),
            _ => None,
        }
    }

    fn is_pure_throw_block(blk: &JirBlock, allowed_classes: &[&str]) -> bool {
        match blk.get_terminator() {
            JirTerminator::ThrowNew {
                exception_class, ..
            } => {
                allowed_classes.contains(&exception_class.as_str())
                    && blk.get_stmts().iter().all(|stmt| match stmt {
                        JirStmt::Assign { expr, .. } => {
                            Self::is_side_effect_and_trap_free_expr(expr)
                        }
                        _ => false,
                    })
            }
            JirTerminator::Rethrow(JirExpr::Local(rloc, _)) => {
                let stmts = blk.get_stmts();
                let Some(JirStmt::Assign {
                    dst,
                    expr: JirExpr::NewObject(cls),
                }) = stmts.last()
                else {
                    return false;
                };
                *dst == *rloc
                    && allowed_classes.contains(&cls.as_str())
                    && stmts[..stmts.len() - 1].iter().all(|stmt| match stmt {
                        JirStmt::Assign { expr, .. } => {
                            Self::is_side_effect_and_trap_free_expr(expr)
                        }
                        _ => false,
                    })
            }
            _ => false,
        }
    }

    fn is_side_effect_and_trap_free_expr(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::Local(_, _)
            | JirExpr::ConstInt(_)
            | JirExpr::ConstLong(_)
            | JirExpr::ConstFloat(_)
            | JirExpr::ConstDouble(_)
            | JirExpr::ConstNull
            | JirExpr::ConstString(_)
            | JirExpr::ConstClass(_)
            | JirExpr::LoadStatic { .. } => true,
            JirExpr::Unary { operand, .. } => Self::is_side_effect_and_trap_free_expr(operand),
            JirExpr::Binary { op, lhs, rhs, .. } => {
                !matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    && Self::is_side_effect_and_trap_free_expr(lhs)
                    && Self::is_side_effect_and_trap_free_expr(rhs)
            }
            _ => false,
        }
    }

    fn collect_derefed_locals_in_expr(expr: &JirExpr, nn: &mut LocalBitSet) {
        match expr {
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object) => {
                if let JirExpr::Local(id, _) = object.as_ref() {
                    nn.insert(*id);
                }
                Self::collect_derefed_locals_in_expr(object, nn);
            }
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                if let JirExpr::Local(id, _) = array.as_ref() {
                    nn.insert(*id);
                }
                Self::collect_derefed_locals_in_expr(array, nn);
                Self::collect_derefed_locals_in_expr(index, nn);
            }
            JirExpr::Unary { operand, .. }
            | JirExpr::NewArray {
                length: operand, ..
            }
            | JirExpr::InstanceOf { expr: operand, .. }
            | JirExpr::CheckCast { expr: operand, .. } => {
                Self::collect_derefed_locals_in_expr(operand, nn);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::collect_derefed_locals_in_expr(lhs, nn);
                Self::collect_derefed_locals_in_expr(rhs, nn);
            }
            JirExpr::Invoke { kind, args, .. } => {
                if matches!(
                    kind,
                    InvokeKind::Virtual | InvokeKind::Interface | InvokeKind::Special
                ) && let Some(JirExpr::Local(id, _)) = args.first()
                {
                    nn.insert(*id);
                }
                for a in args {
                    Self::collect_derefed_locals_in_expr(a, nn);
                }
            }
            _ => {}
        }
    }

    fn match_npe_jump_to_handler(
        blk: &JirBlock,
        blocks: &[JirBlock],
        id_to_idx: &HashMap<BlockId, usize>,
    ) -> Option<(BlockId, LocalId)> {
        let JirTerminator::Goto(target) = blk.get_terminator() else {
            return None;
        };
        let &tidx = id_to_idx.get(target)?;
        let h_ex = blocks[tidx].get_exception_catch_local()?;
        let stmts = blk.get_stmts();
        let last = stmts.last()?;
        let JirStmt::Assign {
            dst,
            expr: JirExpr::NewObject(cls),
        } = last
        else {
            return None;
        };
        if cls != "java/lang/NullPointerException" || *dst != h_ex {
            return None;
        }
        let prefix_pure = stmts[..stmts.len() - 1].iter().all(|s| match s {
            JirStmt::Assign { expr, .. } => Self::is_side_effect_and_trap_free_expr(expr),
            _ => false,
        });
        if prefix_pure {
            Some((*target, h_ex))
        } else {
            None
        }
    }

    fn is_trap_free_with_nn(expr: &JirExpr, nn: &LocalBitSet) -> bool {
        match expr {
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object) => {
                matches!(object.as_ref(), JirExpr::Local(id, _) if nn.contains(id))
            }
            JirExpr::Unary { operand, .. } => Self::is_trap_free_with_nn(operand, nn),
            JirExpr::Binary { op, lhs, rhs, .. } => {
                !matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    && Self::is_trap_free_with_nn(lhs, nn)
                    && Self::is_trap_free_with_nn(rhs, nn)
            }
            _ => Self::is_side_effect_and_trap_free_expr(expr),
        }
    }

    fn is_trap_free_when_aliases_null(
        expr: &JirExpr,
        aliases: &HashSet<LocalId>,
        nn: &LocalBitSet,
    ) -> bool {
        match expr {
            JirExpr::NewObject(_) => true,
            JirExpr::NewArray { length, .. } => {
                matches!(length.as_ref(), JirExpr::ConstInt(n) if *n >= 0)
            }
            JirExpr::CheckCast { expr: inner, .. } => {
                matches!(inner.as_ref(), JirExpr::Local(id, _) if aliases.contains(id))
            }
            JirExpr::Invoke {
                kind: InvokeKind::Static,
                owner,
                name,
                args,
                ..
            } if name == "valueOf"
                && matches!(
                    owner.as_str(),
                    "java/lang/Integer"
                        | "java/lang/Long"
                        | "java/lang/Boolean"
                        | "java/lang/Byte"
                        | "java/lang/Short"
                        | "java/lang/Character"
                        | "java/lang/Float"
                        | "java/lang/Double"
                ) =>
            {
                args.iter()
                    .all(|a| Self::is_trap_free_when_aliases_null(a, aliases, nn))
            }
            _ => Self::is_trap_free_with_nn(expr, nn),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn immediately_dereferences(
        start_idx: usize,
        target_loc: LocalId,
        known_nn: &LocalBitSet,
        blocks: &[JirBlock],
        id_to_idx: &HashMap<BlockId, usize>,
        try_sigs: &TrySignatures,
        required_sig: Option<Option<&Vec<CatchClause>>>,
        required_handler: Option<(BlockId, LocalId)>,
        trivial_inits: &HashSet<String>,
    ) -> bool {
        let mut cur_idx = start_idx;
        let mut aliases: HashSet<LocalId> = HashSet::from([target_loc]);
        let mut cur_nn = known_nn.clone();
        let mut fresh_locals: HashSet<LocalId> = HashSet::new();

        for _hop in 0..4 {
            let blk = &blocks[cur_idx];
            let bid = blk.get_id();
            let blk_sig = try_sigs.get(&bid);
            let sig_matches = || -> bool {
                if let Some(req) = required_sig {
                    if blk_sig == req {
                        return true;
                    }
                    if req.is_none()
                        && let Some(handlers) = blk_sig
                    {
                        return handlers.iter().all(|(_, ct)| {
                            ct.as_deref().is_some_and(|c| !Self::class_may_match_npe(c))
                        });
                    }
                    return false;
                }
                if let Some((h_bid, _)) = required_handler {
                    return blk_sig.is_some_and(|v| {
                        v.iter().any(|(hb, ct)| {
                            *hb == h_bid && ct.as_deref().is_none_or(Self::class_may_match_npe)
                        })
                    });
                }
                false
            };

            for stmt in blk.get_stmts() {
                match stmt {
                    JirStmt::Assign { dst, expr } => {
                        if Self::expr_immediately_derefs_any(expr, &aliases, &cur_nn) {
                            return sig_matches();
                        }
                        if !Self::is_trap_free_when_aliases_null(expr, &aliases, &cur_nn) {
                            return false;
                        }
                        fresh_locals.remove(dst);
                        if let JirExpr::Local(src, _) = expr {
                            if aliases.contains(src) {
                                aliases.insert(*dst);
                            } else {
                                aliases.remove(dst);
                            }
                            if cur_nn.contains(src) {
                                cur_nn.insert(*dst);
                            } else {
                                cur_nn.remove(dst);
                            }
                            if fresh_locals.contains(src) {
                                fresh_locals.insert(*dst);
                            }
                        } else if let JirExpr::CheckCast { expr: inner, .. } = expr {
                            if matches!(inner.as_ref(), JirExpr::Local(id, _) if aliases.contains(id))
                            {
                                aliases.insert(*dst);
                            } else {
                                aliases.remove(dst);
                            }
                            cur_nn.remove(dst);
                        } else {
                            aliases.remove(dst);
                            if matches!(expr, JirExpr::NewObject(_) | JirExpr::NewArray { .. }) {
                                cur_nn.insert(*dst);
                                fresh_locals.insert(*dst);
                            } else if matches!(
                                expr,
                                JirExpr::ConstString(_) | JirExpr::ConstClass(_)
                            ) {
                                cur_nn.insert(*dst);
                            } else {
                                cur_nn.remove(dst);
                            }
                        }
                        if aliases.is_empty() {
                            return false;
                        }
                    }
                    JirStmt::NewInstance {
                        dst,
                        class_name,
                        desc,
                        args,
                    } => {
                        if desc == "()V"
                            && args.is_empty()
                            && trivial_inits.contains(class_name.as_str())
                        {
                            if let Some(d) = dst {
                                aliases.remove(d);
                                cur_nn.insert(*d);
                                fresh_locals.insert(*d);
                                if aliases.is_empty() {
                                    return false;
                                }
                            }
                            continue;
                        }
                        return false;
                    }
                    JirStmt::StoreField { object, value, .. } => {
                        if matches!(object, JirExpr::Local(id, _) if aliases.contains(id))
                            && Self::is_trap_free_when_aliases_null(value, &aliases, &cur_nn)
                        {
                            return sig_matches();
                        }
                        if matches!(object, JirExpr::Local(id, _) if fresh_locals.contains(id))
                            && Self::is_trap_free_when_aliases_null(value, &aliases, &cur_nn)
                        {
                            continue;
                        }
                        return false;
                    }
                    JirStmt::StoreArray {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        if matches!(array, JirExpr::Local(id, _) if aliases.contains(id))
                            && Self::is_trap_free_with_nn(index, &cur_nn)
                            && Self::is_trap_free_with_nn(value, &cur_nn)
                        {
                            return sig_matches();
                        }
                        return false;
                    }
                    JirStmt::Invoke {
                        dst,
                        kind,
                        owner,
                        name,
                        desc,
                        args,
                        ..
                    } => {
                        if matches!(
                            kind,
                            InvokeKind::Virtual | InvokeKind::Interface | InvokeKind::Special
                        ) && matches!(args.first(), Some(JirExpr::Local(id, _)) if aliases.contains(id))
                            && args[1..]
                                .iter()
                                .all(|a| Self::is_trap_free_when_aliases_null(a, &aliases, &cur_nn))
                        {
                            return sig_matches();
                        }
                        if *kind == InvokeKind::Special
                            && name == "<init>"
                            && desc == "()V"
                            && args.len() == 1
                            && matches!(&args[0], JirExpr::Local(id, _) if fresh_locals.contains(id))
                            && trivial_inits.contains(owner.as_str())
                        {
                            continue;
                        }
                        if *kind == InvokeKind::Static
                            && name == "valueOf"
                            && matches!(
                                owner.as_str(),
                                "java/lang/Integer"
                                    | "java/lang/Long"
                                    | "java/lang/Boolean"
                                    | "java/lang/Byte"
                                    | "java/lang/Short"
                                    | "java/lang/Character"
                                    | "java/lang/Float"
                                    | "java/lang/Double"
                            )
                            && args
                                .iter()
                                .all(|a| Self::is_trap_free_when_aliases_null(a, &aliases, &cur_nn))
                        {
                            if let Some(d) = dst {
                                aliases.remove(d);
                                cur_nn.insert(*d);
                                if aliases.is_empty() {
                                    return false;
                                }
                            }
                            continue;
                        }
                        return false;
                    }
                    _ => return false,
                }
            }

            match blk.get_terminator() {
                JirTerminator::Goto(next_id) => {
                    let Some(&nidx) = id_to_idx.get(next_id) else {
                        return false;
                    };
                    if nidx == cur_idx {
                        return false;
                    }
                    cur_idx = nidx;
                }
                JirTerminator::CondBranch { lhs, rhs, .. } => {
                    if Self::expr_immediately_derefs_any(lhs, &aliases, &cur_nn)
                        || (Self::is_trap_free_with_nn(lhs, &cur_nn)
                            && Self::expr_immediately_derefs_any(rhs, &aliases, &cur_nn))
                    {
                        return sig_matches();
                    }
                    return false;
                }
                JirTerminator::Return(Some(e)) => {
                    return Self::expr_immediately_derefs_any(e, &aliases, &cur_nn)
                        && sig_matches();
                }
                _ => return false,
            }
        }
        false
    }

    fn expr_immediately_derefs_any(
        expr: &JirExpr,
        aliases: &HashSet<LocalId>,
        nn: &LocalBitSet,
    ) -> bool {
        match expr {
            JirExpr::ArrayLength(a) | JirExpr::StringUtf16Bytes(a) => {
                matches!(a.as_ref(), JirExpr::Local(id, _) if aliases.contains(id))
            }
            JirExpr::LoadField { object, .. } => {
                matches!(object.as_ref(), JirExpr::Local(id, _) if aliases.contains(id))
            }
            JirExpr::LoadArray { array, .. } => {
                matches!(array.as_ref(), JirExpr::Local(id, _) if aliases.contains(id))
            }
            JirExpr::Unary { operand, .. } => {
                Self::expr_immediately_derefs_any(operand, aliases, nn)
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::expr_immediately_derefs_any(lhs, aliases, nn)
                    || (Self::is_trap_free_with_nn(lhs, nn)
                        && Self::expr_immediately_derefs_any(rhs, aliases, nn))
            }
            JirExpr::Invoke { kind, args, .. } => {
                matches!(
                    kind,
                    InvokeKind::Virtual | InvokeKind::Interface | InvokeKind::Special
                ) && matches!(args.first(), Some(JirExpr::Local(id, _)) if aliases.contains(id))
                    && args[1..]
                        .iter()
                        .all(|a| Self::is_trap_free_when_aliases_null(a, aliases, nn))
            }
            _ => false,
        }
    }

    fn match_inline_len_bounds_guard(
        lhs: &JirExpr,
        rhs: &JirExpr,
        cmp: JirCmp,
        true_target: BlockId,
        false_target: BlockId,
    ) -> Option<(LocalId, LocalId, BlockId, BlockId)> {
        match (lhs, rhs) {
            (JirExpr::ArrayLength(arr), JirExpr::Local(idx_id, idx_ty)) if idx_ty.is_int_like() => {
                let JirExpr::Local(arr_id, _) = arr.as_ref() else {
                    return None;
                };
                match cmp {
                    JirCmp::UnsignedLe => Some((*arr_id, *idx_id, true_target, false_target)),
                    JirCmp::UnsignedGt => Some((*arr_id, *idx_id, false_target, true_target)),
                    _ => None,
                }
            }
            (JirExpr::Local(idx_id, idx_ty), JirExpr::ArrayLength(arr)) if idx_ty.is_int_like() => {
                let JirExpr::Local(arr_id, _) = arr.as_ref() else {
                    return None;
                };
                match cmp {
                    JirCmp::UnsignedGe => Some((*arr_id, *idx_id, true_target, false_target)),
                    JirCmp::UnsignedLt => Some((*arr_id, *idx_id, false_target, true_target)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn match_const_unsigned_bounds_guard(
        lhs: &JirExpr,
        rhs: &JirExpr,
        cmp: JirCmp,
        true_target: BlockId,
        false_target: BlockId,
    ) -> Option<(LocalId, i32, BlockId, BlockId)> {
        match (lhs, rhs) {
            (JirExpr::Local(idx_id, idx_ty), JirExpr::ConstInt(k))
                if idx_ty.is_int_like() && *k > 0 =>
            {
                match cmp {
                    JirCmp::UnsignedGe => Some((*idx_id, *k, true_target, false_target)),
                    JirCmp::UnsignedLt => Some((*idx_id, *k, false_target, true_target)),
                    JirCmp::UnsignedGt if *k < i32::MAX => {
                        Some((*idx_id, *k + 1, true_target, false_target))
                    }
                    JirCmp::UnsignedLe if *k < i32::MAX => {
                        Some((*idx_id, *k + 1, false_target, true_target))
                    }
                    _ => None,
                }
            }
            (JirExpr::ConstInt(k), JirExpr::Local(idx_id, idx_ty))
                if idx_ty.is_int_like() && *k > 0 =>
            {
                match cmp {
                    JirCmp::UnsignedLe => Some((*idx_id, *k, true_target, false_target)),
                    JirCmp::UnsignedGt => Some((*idx_id, *k, false_target, true_target)),
                    JirCmp::UnsignedLt if *k < i32::MAX => {
                        Some((*idx_id, *k + 1, true_target, false_target))
                    }
                    JirCmp::UnsignedGe if *k < i32::MAX => {
                        Some((*idx_id, *k + 1, false_target, true_target))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn match_neg_array_size_guard(
        lhs: &JirExpr,
        rhs: &JirExpr,
        cmp: JirCmp,
        true_target: BlockId,
        false_target: BlockId,
    ) -> Option<(LocalId, BlockId, BlockId)> {
        match (lhs, rhs) {
            (JirExpr::Local(len_id, ty), JirExpr::ConstInt(0)) if ty.is_int_like() => match cmp {
                JirCmp::Lt => Some((*len_id, true_target, false_target)),
                JirCmp::Ge => Some((*len_id, false_target, true_target)),
                _ => None,
            },
            (JirExpr::ConstInt(0), JirExpr::Local(len_id, ty)) if ty.is_int_like() => match cmp {
                JirCmp::Gt => Some((*len_id, true_target, false_target)),
                JirCmp::Le => Some((*len_id, false_target, true_target)),
                _ => None,
            },
            _ => None,
        }
    }

    fn match_same_type_instanceof_branch(
        lhs: &JirExpr,
        rhs: &JirExpr,
        cmp: JirCmp,
        true_target: BlockId,
        false_target: BlockId,
    ) -> Option<(LocalId, BlockId)> {
        let (loc_id, const_val) = match (lhs, rhs) {
            (JirExpr::InstanceOf { expr, class_name }, JirExpr::ConstInt(c)) => match expr.as_ref()
            {
                JirExpr::Local(id, JavaType::Object(cls)) if cls == class_name => (*id, *c),
                _ => return None,
            },
            (JirExpr::ConstInt(c), JirExpr::InstanceOf { expr, class_name }) => match expr.as_ref()
            {
                JirExpr::Local(id, JavaType::Object(cls)) if cls == class_name => (*id, *c),
                _ => return None,
            },
            _ => return None,
        };
        match (const_val, cmp) {
            (1, JirCmp::Eq) | (0, JirCmp::Ne) => Some((loc_id, true_target)),
            (1, JirCmp::Ne) | (0, JirCmp::Eq) => Some((loc_id, false_target)),
            _ => None,
        }
    }

    fn immediately_indexes_array(blk: &JirBlock, arr_loc: LocalId, idx_loc: LocalId) -> bool {
        for stmt in blk.get_stmts() {
            match stmt {
                JirStmt::Assign { dst, expr } => {
                    if Self::expr_immediately_indexes(expr, arr_loc, idx_loc) {
                        return true;
                    }
                    if !Self::is_side_effect_and_trap_free_expr(expr)
                        || *dst == arr_loc
                        || *dst == idx_loc
                    {
                        return false;
                    }
                }
                JirStmt::StoreArray { array, index, .. } => {
                    return matches!(array, JirExpr::Local(a, _) if *a == arr_loc)
                        && matches!(index, JirExpr::Local(i, _) if *i == idx_loc);
                }
                _ => return false,
            }
        }
        match blk.get_terminator() {
            JirTerminator::TableSwitch { index, .. }
            | JirTerminator::LookupSwitch { key: index, .. }
            | JirTerminator::Return(Some(index)) => {
                Self::expr_immediately_indexes(index, arr_loc, idx_loc)
            }
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::expr_immediately_indexes(lhs, arr_loc, idx_loc)
                    || (Self::is_side_effect_and_trap_free_expr(lhs)
                        && Self::expr_immediately_indexes(rhs, arr_loc, idx_loc))
            }
            _ => false,
        }
    }

    fn immediately_indexes_static_array(
        blk: &JirBlock,
        idx_loc: LocalId,
        expected_len: i32,
        static_array_lengths: &HashMap<(String, String), i32>,
    ) -> bool {
        if static_array_lengths.is_empty() {
            return false;
        }
        for stmt in blk.get_stmts() {
            match stmt {
                JirStmt::Assign { dst, expr } => {
                    if Self::expr_immediately_indexes_static(
                        expr,
                        idx_loc,
                        expected_len,
                        static_array_lengths,
                    ) {
                        return true;
                    }
                    if !Self::is_side_effect_and_trap_free_expr(expr) || *dst == idx_loc {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        match blk.get_terminator() {
            JirTerminator::TableSwitch { index, .. }
            | JirTerminator::LookupSwitch { key: index, .. }
            | JirTerminator::Return(Some(index)) => Self::expr_immediately_indexes_static(
                index,
                idx_loc,
                expected_len,
                static_array_lengths,
            ),
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::expr_immediately_indexes_static(
                    lhs,
                    idx_loc,
                    expected_len,
                    static_array_lengths,
                ) || (Self::is_side_effect_and_trap_free_expr(lhs)
                    && Self::expr_immediately_indexes_static(
                        rhs,
                        idx_loc,
                        expected_len,
                        static_array_lengths,
                    ))
            }
            _ => false,
        }
    }

    fn expr_immediately_indexes_static(
        expr: &JirExpr,
        idx_loc: LocalId,
        expected_len: i32,
        static_array_lengths: &HashMap<(String, String), i32>,
    ) -> bool {
        match expr {
            JirExpr::LoadArray { array, index, .. } => {
                if !matches!(index.as_ref(), JirExpr::Local(i, _) if *i == idx_loc) {
                    return false;
                }
                if let JirExpr::LoadStatic { owner, name, .. } = array.as_ref() {
                    return static_array_lengths.get(&(owner.clone(), name.clone()))
                        == Some(&expected_len);
                }
                false
            }
            JirExpr::Unary { operand, .. } => Self::expr_immediately_indexes_static(
                operand,
                idx_loc,
                expected_len,
                static_array_lengths,
            ),
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::expr_immediately_indexes_static(
                    lhs,
                    idx_loc,
                    expected_len,
                    static_array_lengths,
                ) || (Self::is_side_effect_and_trap_free_expr(lhs)
                    && Self::expr_immediately_indexes_static(
                        rhs,
                        idx_loc,
                        expected_len,
                        static_array_lengths,
                    ))
            }
            _ => false,
        }
    }

    fn immediately_allocates_array(blk: &JirBlock, len_loc: LocalId) -> bool {
        for stmt in blk.get_stmts() {
            match stmt {
                JirStmt::Assign { dst, expr } => {
                    if let JirExpr::NewArray { length, .. } = expr
                        && matches!(length.as_ref(), JirExpr::Local(l, _) if *l == len_loc)
                    {
                        return true;
                    }
                    if !Self::is_side_effect_and_trap_free_expr(expr) || *dst == len_loc {
                        return false;
                    }
                }
                JirStmt::StoreField { object, value, .. } => {
                    if let JirExpr::NewArray { length, .. } = value
                        && matches!(length.as_ref(), JirExpr::Local(l, _) if *l == len_loc)
                        && matches!(object, JirExpr::Local(_, _))
                    {
                        return true;
                    }
                    return false;
                }
                _ => return false,
            }
        }
        false
    }

    fn eliminate_dead_array_lengths(method: &mut JirMethod) -> usize {
        let mut use_counts: HashMap<LocalId, usize> = HashMap::new();
        fn count_expr(e: &JirExpr, counts: &mut HashMap<LocalId, usize>) {
            match e {
                JirExpr::Local(id, _) => *counts.entry(*id).or_insert(0) += 1,
                JirExpr::LoadField { object, .. }
                | JirExpr::ArrayLength(object)
                | JirExpr::StringUtf16Bytes(object)
                | JirExpr::NewArray { length: object, .. }
                | JirExpr::InstanceOf { expr: object, .. }
                | JirExpr::CheckCast { expr: object, .. }
                | JirExpr::Unary {
                    operand: object, ..
                } => count_expr(object, counts),
                JirExpr::LoadArray { array, index, .. }
                | JirExpr::LoadUtf16CharLE {
                    byte_array: array,
                    byte_index: index,
                }
                | JirExpr::Binary {
                    lhs: array,
                    rhs: index,
                    ..
                } => {
                    count_expr(array, counts);
                    count_expr(index, counts);
                }
                JirExpr::Select {
                    lhs,
                    rhs,
                    true_val,
                    false_val,
                    ..
                } => {
                    for s in [lhs, rhs, true_val, false_val] {
                        count_expr(s, counts);
                    }
                }
                JirExpr::Invoke { args, .. }
                | JirExpr::InvokeDynamicLambda {
                    captured_args: args,
                    ..
                } => {
                    for a in args {
                        count_expr(a, counts);
                    }
                }
                _ => {}
            }
        }
        for blk in method.get_blocks() {
            for stmt in blk.get_stmts() {
                match stmt {
                    JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                        count_expr(expr, &mut use_counts);
                    }
                    JirStmt::StoreField { object, value, .. } => {
                        count_expr(object, &mut use_counts);
                        count_expr(value, &mut use_counts);
                    }
                    JirStmt::StoreArray {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        count_expr(array, &mut use_counts);
                        count_expr(index, &mut use_counts);
                        count_expr(value, &mut use_counts);
                    }
                    JirStmt::Invoke { args, .. }
                    | JirStmt::NewInstance { args, .. }
                    | JirStmt::StringConcat { args, .. } => {
                        for a in args {
                            count_expr(a, &mut use_counts);
                        }
                    }
                    _ => {}
                }
            }
            match blk.get_terminator() {
                JirTerminator::CondBranch { lhs, rhs, .. } => {
                    count_expr(lhs, &mut use_counts);
                    count_expr(rhs, &mut use_counts);
                }
                JirTerminator::TableSwitch { index: e, .. }
                | JirTerminator::LookupSwitch { key: e, .. }
                | JirTerminator::Return(Some(e))
                | JirTerminator::Rethrow(e) => count_expr(e, &mut use_counts),
                _ => {}
            }
        }

        let mut removed = 0usize;
        for blk in method.get_blocks_mut() {
            let stmts = blk.get_stmts();
            let mut drop_indices: Vec<usize> = Vec::new();
            for i in 0..stmts.len() {
                let JirStmt::Assign {
                    dst,
                    expr: JirExpr::ArrayLength(arr),
                } = &stmts[i]
                else {
                    continue;
                };
                let JirExpr::Local(arr_loc, _) = arr.as_ref() else {
                    continue;
                };
                let globally_unused = use_counts.get(dst).copied().unwrap_or(0) == 0;
                let immediately_overwritten = stmts.get(i + 1).is_some_and(|next| {
                    matches!(next, JirStmt::Assign { dst: nd, expr } if nd == dst && !Self::expr_uses_local(expr, *dst))
                });
                if !globally_unused && !immediately_overwritten {
                    continue;
                }
                let mut derefed_soon = false;
                let aliases = HashSet::from([*arr_loc]);
                let empty_nn = LocalBitSet::default();
                for next in &stmts[i + 1..] {
                    match next {
                        JirStmt::Assign { dst: nd, expr } => {
                            if Self::expr_immediately_derefs_any(expr, &aliases, &empty_nn) {
                                derefed_soon = true;
                                break;
                            }
                            if *nd == *arr_loc || !Self::is_side_effect_and_trap_free_expr(expr) {
                                break;
                            }
                        }
                        JirStmt::StoreArray {
                            array,
                            index,
                            value,
                            ..
                        } => {
                            if matches!(array, JirExpr::Local(a, _) if *a == *arr_loc)
                                && Self::is_side_effect_and_trap_free_expr(index)
                                && Self::is_side_effect_and_trap_free_expr(value)
                            {
                                derefed_soon = true;
                            }
                            break;
                        }
                        JirStmt::Invoke { args, .. } => {
                            if args
                                .iter()
                                .any(|a| Self::expr_immediately_derefs_any(a, &aliases, &empty_nn))
                            {
                                derefed_soon = true;
                            }
                            break;
                        }
                        _ => break,
                    }
                }
                if derefed_soon {
                    drop_indices.push(i);
                }
            }
            if !drop_indices.is_empty() {
                removed += drop_indices.len();
                let mut di = 0usize;
                let mut idx = 0usize;
                blk.get_stmts_mut().retain(|_| {
                    let drop_this = di < drop_indices.len() && drop_indices[di] == idx;
                    if drop_this {
                        di += 1;
                    }
                    idx += 1;
                    !drop_this
                });
            }
        }
        removed
    }

    fn expr_uses_local(expr: &JirExpr, target: LocalId) -> bool {
        match expr {
            JirExpr::Local(id, _) => *id == target,
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::expr_uses_local(object, target),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            }
            | JirExpr::Binary {
                lhs: array,
                rhs: index,
                ..
            } => Self::expr_uses_local(array, target) || Self::expr_uses_local(index, target),
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::expr_uses_local(lhs, target)
                    || Self::expr_uses_local(rhs, target)
                    || Self::expr_uses_local(true_val, target)
                    || Self::expr_uses_local(false_val, target)
            }
            JirExpr::Invoke { args, .. }
            | JirExpr::InvokeDynamicLambda {
                captured_args: args,
                ..
            } => args.iter().any(|a| Self::expr_uses_local(a, target)),
            _ => false,
        }
    }

    fn fold_boxed_integer_cache(method: &mut JirMethod, ctx: &SimplifyContext) -> usize {
        if ctx.integer_cache_fields.is_empty() {
            return 0;
        }
        let blocks = method.get_blocks();
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let try_sigs = Self::build_try_signatures(method);

        let mut def_counts: HashMap<LocalId, usize> = HashMap::new();
        let mut cache_local_candidates: HashSet<LocalId> = HashSet::new();
        for blk in blocks {
            for stmt in blk.get_stmts() {
                let def_loc = match stmt {
                    JirStmt::Assign { dst, expr } => {
                        if let JirExpr::LoadStatic { owner, name, .. } = expr
                            && ctx
                                .integer_cache_fields
                                .contains(&(owner.clone(), name.clone()))
                        {
                            cache_local_candidates.insert(*dst);
                        }
                        Some(*dst)
                    }
                    JirStmt::Invoke { dst, .. } | JirStmt::NewInstance { dst, .. } => *dst,
                    JirStmt::StringConcat { dst, .. } => Some(*dst),
                    _ => None,
                };
                if let Some(d) = def_loc {
                    *def_counts.entry(d).or_insert(0) += 1;
                }
            }
        }
        let cache_locals: HashSet<LocalId> = cache_local_candidates
            .into_iter()
            .filter(|id| def_counts.get(id).copied().unwrap_or(0) == 1)
            .collect();

        let match_integer_value_of = |stmt: &JirStmt| -> Option<(LocalId, JirExpr)> {
            match stmt {
                JirStmt::Assign {
                    dst,
                    expr:
                        JirExpr::Invoke {
                            kind: InvokeKind::Static,
                            owner,
                            name,
                            desc,
                            args,
                            ..
                        },
                } if owner == "java/lang/Integer"
                    && name == "valueOf"
                    && desc == "(I)Ljava/lang/Integer;"
                    && args.len() == 1 =>
                {
                    Some((*dst, args[0].clone()))
                }
                JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner,
                    name,
                    desc,
                    args,
                    ..
                } if owner == "java/lang/Integer"
                    && name == "valueOf"
                    && desc == "(I)Ljava/lang/Integer;"
                    && args.len() == 1 =>
                {
                    Some((*dst, args[0].clone()))
                }
                _ => None,
            }
        };

        let mut rewrites: Vec<(usize, LocalId, JirExpr, BlockId)> = Vec::new();
        for (bi, blk) in blocks.iter().enumerate() {
            let JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } = blk.get_terminator()
            else {
                continue;
            };
            let (idx_expr, new_bid, cache_bid) = match (lhs, rhs, cmp) {
                (e, JirExpr::ConstInt(256), JirCmp::UnsignedGe) => (e, *true_target, *false_target),
                (e, JirExpr::ConstInt(256), JirCmp::UnsignedLt) => (e, *false_target, *true_target),
                (JirExpr::ConstInt(256), e, JirCmp::UnsignedLe) => (e, *true_target, *false_target),
                (JirExpr::ConstInt(256), e, JirCmp::UnsignedGt) => (e, *false_target, *true_target),
                _ => continue,
            };
            if new_bid == cache_bid {
                continue;
            }
            let x_expr = match idx_expr {
                JirExpr::Binary {
                    op: BinaryOp::Add,
                    lhs: a,
                    rhs: b,
                    ..
                } => match (a.as_ref(), b.as_ref()) {
                    (x, JirExpr::ConstInt(128)) | (JirExpr::ConstInt(128), x) => x.clone(),
                    _ => continue,
                },
                JirExpr::Local(idx_loc, _) => {
                    let Some(JirStmt::Assign {
                        dst,
                        expr:
                            JirExpr::Binary {
                                op: BinaryOp::Add,
                                lhs: a,
                                rhs: b,
                                ..
                            },
                    }) = blk.get_stmts().last()
                    else {
                        continue;
                    };
                    if dst != idx_loc {
                        continue;
                    }
                    match (a.as_ref(), b.as_ref()) {
                        (x, JirExpr::ConstInt(128)) | (JirExpr::ConstInt(128), x) => x.clone(),
                        _ => continue,
                    }
                }
                _ => continue,
            };

            let (Some(&new_idx), Some(&cache_idx)) =
                (id_to_idx.get(&new_bid), id_to_idx.get(&cache_bid))
            else {
                continue;
            };
            let b_sig = try_sigs.get(&blk.get_id());
            if try_sigs.get(&new_bid) != b_sig || try_sigs.get(&cache_bid) != b_sig {
                continue;
            }
            let new_blk = &blocks[new_idx];
            let cache_blk = &blocks[cache_idx];
            let (JirTerminator::Goto(m1), JirTerminator::Goto(m2)) =
                (new_blk.get_terminator(), cache_blk.get_terminator())
            else {
                continue;
            };
            if m1 != m2 {
                continue;
            }
            let merge_bid = *m1;

            if cache_blk.get_stmts().len() != 1 {
                continue;
            }
            let JirStmt::Assign {
                dst: cache_dst,
                expr: JirExpr::LoadArray { array, index, .. },
            } = &cache_blk.get_stmts()[0]
            else {
                continue;
            };
            let is_int_cache = match array.as_ref() {
                JirExpr::LoadStatic { owner, name, .. } => ctx
                    .integer_cache_fields
                    .contains(&(owner.clone(), name.clone())),
                JirExpr::Local(c_loc, _) => cache_locals.contains(c_loc),
                _ => false,
            };
            if !is_int_cache || index.as_ref() != idx_expr {
                continue;
            }

            let new_stmts = new_blk.get_stmts();
            let is_dummy_box_alloc = |s: &JirStmt| -> bool {
                matches!(
                    s,
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::NewObject(cls),
                    } if dst == cache_dst && cls == "java/lang/Integer"
                ) || match_integer_value_of(s)
                    .is_some_and(|(d, arg)| d == *cache_dst && arg == JirExpr::ConstInt(0))
            };
            let valid_new = match new_stmts {
                [s0] => match_integer_value_of(s0)
                    .is_some_and(|(d, arg)| d == *cache_dst && arg == x_expr),
                [s0, s1] => {
                    is_dummy_box_alloc(s0)
                        && match_integer_value_of(s1)
                            .is_some_and(|(d, arg)| d == *cache_dst && arg == x_expr)
                }
                _ => false,
            };
            if !valid_new {
                continue;
            }

            rewrites.push((bi, *cache_dst, x_expr, merge_bid));
        }

        let count = rewrites.len();
        for (bi, res_dst, x_expr, merge_bid) in rewrites {
            let blk = &mut method.get_blocks_mut()[bi];
            blk.get_stmts_mut().push(JirStmt::Assign {
                dst: res_dst,
                expr: JirExpr::Invoke {
                    kind: InvokeKind::Static,
                    owner: "java/lang/Integer".to_string(),
                    name: "valueOf".to_string(),
                    desc: "(I)Ljava/lang/Integer;".to_string(),
                    args: vec![x_expr],
                    return_type: JavaType::Object("java/lang/Integer".to_string()),
                },
            });
            blk.set_terminator(JirTerminator::Goto(merge_bid));
        }
        count
    }

    fn unmerge_switch_case_tails(method: &mut JirMethod) -> usize {
        let mut switch_blocks: Vec<usize> = Vec::new();
        for (i, blk) in method.get_blocks().iter().enumerate() {
            if matches!(
                blk.get_terminator(),
                JirTerminator::TableSwitch { .. } | JirTerminator::LookupSwitch { .. }
            ) {
                switch_blocks.push(i);
            }
        }
        if switch_blocks.is_empty() {
            return 0;
        }

        let mut total_inlined = 0usize;
        for _round in 0..4 {
            let blocks = method.get_blocks();
            let id_to_idx: HashMap<BlockId, usize> = blocks
                .iter()
                .enumerate()
                .map(|(i, b)| (b.get_id(), i))
                .collect();
            let pred_counts = Self::compute_pred_counts(blocks);
            let try_sigs = Self::build_try_signatures(method);
            let handler_targets: HashSet<BlockId> = method
                .get_exception_handlers()
                .iter()
                .map(|h| h.get_handler_block())
                .collect();

            let mut case_targets: HashSet<BlockId> = HashSet::new();
            let mut default_targets: HashSet<BlockId> = HashSet::new();
            for blk in blocks {
                match blk.get_terminator() {
                    JirTerminator::TableSwitch {
                        targets,
                        default_target,
                        ..
                    } => {
                        default_targets.insert(*default_target);
                        for &t in targets {
                            if t != *default_target {
                                case_targets.insert(t);
                            }
                        }
                    }
                    JirTerminator::LookupSwitch {
                        cases,
                        default_target,
                        ..
                    } => {
                        default_targets.insert(*default_target);
                        for &(_, t) in cases {
                            if t != *default_target {
                                case_targets.insert(t);
                            }
                        }
                    }
                    _ => {}
                }
            }

            let mut arm_blocks: HashSet<BlockId> = HashSet::new();
            let mut q: VecDeque<BlockId> = case_targets.iter().copied().collect();
            while let Some(bid) = q.pop_front() {
                if !arm_blocks.insert(bid) {
                    continue;
                }
                let Some(&bi) = id_to_idx.get(&bid) else {
                    continue;
                };
                for succ in blocks[bi].get_terminator().targets() {
                    if !default_targets.contains(&succ)
                        && !arm_blocks.contains(&succ)
                        && !handler_targets.contains(&succ)
                        && pred_counts.get(&succ).copied().unwrap_or(0) <= 6
                    {
                        q.push_back(succ);
                    }
                }
            }

            let mut inlines: Vec<(usize, Vec<JirStmt>, JirTerminator)> = Vec::new();
            for (bi, blk) in blocks.iter().enumerate() {
                if !arm_blocks.contains(&blk.get_id()) {
                    continue;
                }
                let JirTerminator::Goto(target) = blk.get_terminator() else {
                    continue;
                };
                if *target == blk.get_id()
                    || default_targets.contains(target)
                    || handler_targets.contains(target)
                {
                    continue;
                }
                if try_sigs.get(&blk.get_id()) != try_sigs.get(target) {
                    continue;
                }
                let Some(&ti) = id_to_idx.get(target) else {
                    continue;
                };
                let tblk = &blocks[ti];
                if tblk.get_exception_catch_local().is_some()
                    || tblk
                        .get_stmts()
                        .iter()
                        .any(|s| matches!(s, JirStmt::DiagnosticStub { .. }))
                {
                    continue;
                }
                let target_is_case = case_targets.contains(target);
                let target_ends_cleanly = match tblk.get_terminator() {
                    JirTerminator::Goto(next) => *next != *target && *next != blk.get_id(),
                    JirTerminator::Return(_) => true,
                    _ => false,
                };
                if !target_ends_cleanly {
                    continue;
                }
                let t_preds = pred_counts.get(target).copied().unwrap_or(0);
                let should_inline = if target_is_case {
                    tblk.get_stmts().len() <= 8
                } else {
                    (2..=6).contains(&t_preds)
                        && tblk.get_stmts().len() <= 4
                        && match tblk.get_terminator() {
                            JirTerminator::Goto(next) => {
                                default_targets.contains(next)
                                    || pred_counts.get(next).copied().unwrap_or(0) >= 2
                            }
                            JirTerminator::Return(_) => true,
                            _ => false,
                        }
                };
                if should_inline {
                    inlines.push((bi, tblk.get_stmts().to_vec(), tblk.get_terminator().clone()));
                }
            }

            if inlines.is_empty() {
                break;
            }
            total_inlined += inlines.len();
            for (bi, stmts, term) in inlines {
                let blk = &mut method.get_blocks_mut()[bi];
                blk.get_stmts_mut().extend(stmts);
                blk.set_terminator(term);
            }
        }
        total_inlined
    }

    fn split_shared_throw_blocks(method: &mut JirMethod, final_layout: bool) {
        let blocks = method.get_blocks();
        if blocks.len() <= 2 {
            return;
        }
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();
        let pred_counts = Self::compute_pred_counts(blocks);
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let try_sigs = Self::build_try_signatures(method);

        let shared_throws: HashSet<BlockId> = blocks
            .iter()
            .skip(1)
            .filter(|b| {
                !handler_targets.contains(&b.get_id())
                    && b.get_exception_catch_local().is_none()
                    && b.get_stmts().len() <= 1
                    && (matches!(b.get_terminator(), JirTerminator::ThrowNew { .. })
                        || (final_layout
                            && b.get_stmts().is_empty()
                            && matches!(
                                b.get_terminator(),
                                JirTerminator::Rethrow(JirExpr::Local(..))
                                    | JirTerminator::Return(None)
                            )))
                    && {
                        let p = pred_counts.get(&b.get_id()).copied().unwrap_or(0);
                        (2..=12).contains(&p)
                    }
            })
            .map(|b| b.get_id())
            .collect();

        if shared_throws.is_empty() {
            return;
        }

        let mut next_id = blocks.iter().map(|b| b.get_id().0).max().unwrap_or(0) + 1;
        let mut new_blocks: Vec<JirBlock> = Vec::new();
        let mut new_handlers: Vec<JirExceptionHandler> = Vec::new();
        let mut rewrites: Vec<(usize, bool, BlockId)> = Vec::new();
        let mut remaining: HashMap<BlockId, usize> = shared_throws
            .iter()
            .map(|&tid| (tid, pred_counts.get(&tid).copied().unwrap_or(0)))
            .collect();

        for (bi, blk) in blocks.iter().enumerate() {
            let JirTerminator::CondBranch {
                true_target,
                false_target,
                ..
            } = blk.get_terminator()
            else {
                continue;
            };
            if true_target == false_target {
                continue;
            }
            for (is_true, target, other) in [
                (true, *true_target, *false_target),
                (false, *false_target, *true_target),
            ] {
                if !shared_throws.contains(&target) {
                    continue;
                }
                let other_is_throw = id_to_idx.get(&other).is_some_and(|&oi| {
                    matches!(
                        blocks[oi].get_terminator(),
                        JirTerminator::ThrowNew { .. } | JirTerminator::Rethrow(_)
                    )
                });
                if other_is_throw {
                    continue;
                }
                let rem = remaining.get_mut(&target).unwrap();
                if *rem <= 1 {
                    continue;
                }
                *rem -= 1;
                let fresh_id = BlockId(next_id);
                next_id += 1;
                let orig = &blocks[id_to_idx[&target]];
                new_blocks.push(JirBlock::new(
                    fresh_id,
                    orig.get_source_va(),
                    orig.get_stmts().to_vec(),
                    orig.get_terminator().clone(),
                ));
                if let Some(handlers) = try_sigs.get(&target) {
                    for (hb, ct) in handlers {
                        new_handlers.push(JirExceptionHandler::new(fresh_id, *hb, ct.clone()));
                    }
                }
                rewrites.push((bi, is_true, fresh_id));
            }
        }

        for (bi, is_true, fresh_id) in rewrites {
            let mut term = method.get_blocks()[bi].get_terminator().clone();
            if let JirTerminator::CondBranch {
                true_target,
                false_target,
                ..
            } = &mut term
            {
                if is_true {
                    *true_target = fresh_id;
                } else {
                    *false_target = fresh_id;
                }
            }
            method.get_blocks_mut()[bi].set_terminator(term);
        }
        method.get_blocks_mut().extend(new_blocks);
        method.get_exception_handlers_mut().extend(new_handlers);
    }

    fn expr_immediately_indexes(expr: &JirExpr, arr_loc: LocalId, idx_loc: LocalId) -> bool {
        match expr {
            JirExpr::LoadArray { array, index, .. } => {
                matches!(array.as_ref(), JirExpr::Local(a, _) if *a == arr_loc)
                    && matches!(index.as_ref(), JirExpr::Local(i, _) if *i == idx_loc)
            }
            JirExpr::Unary { operand, .. } => {
                Self::expr_immediately_indexes(operand, arr_loc, idx_loc)
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::expr_immediately_indexes(lhs, arr_loc, idx_loc)
                    || (Self::is_side_effect_and_trap_free_expr(lhs)
                        && Self::expr_immediately_indexes(rhs, arr_loc, idx_loc))
            }
            _ => false,
        }
    }

    fn fold_trampolines(method: &mut JirMethod) -> usize {
        let blocks = method.get_blocks();
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let try_sigs = Self::build_try_signatures(method);

        let mut updates: Vec<(usize, JirTerminator)> = Vec::new();
        for (bi, blk) in blocks.iter().enumerate() {
            let JirTerminator::Goto(target) = blk.get_terminator() else {
                continue;
            };
            if *target == blk.get_id() {
                continue;
            }
            let Some(&ti) = id_to_idx.get(target) else {
                continue;
            };
            let target_blk = &blocks[ti];
            if !target_blk.get_stmts().is_empty() {
                continue;
            }
            match target_blk.get_terminator() {
                JirTerminator::Return(_) => {
                    updates.push((bi, target_blk.get_terminator().clone()));
                }
                JirTerminator::ThrowNew { .. } | JirTerminator::Rethrow(_)
                    if try_sigs.get(&blk.get_id()) == try_sigs.get(target) =>
                {
                    updates.push((bi, target_blk.get_terminator().clone()));
                }
                _ => {}
            }
        }

        let count = updates.len();
        for (bi, term) in updates {
            method.get_blocks_mut()[bi].set_terminator(term);
        }
        count
    }

    fn fold_switch_bounds_guards(method: &mut JirMethod) -> usize {
        let blocks = method.get_blocks();
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let try_sigs = Self::build_try_signatures(method);

        let mut updates: Vec<(usize, JirTerminator)> = Vec::new();
        for (bi, blk) in blocks.iter().enumerate() {
            match blk.get_terminator() {
                JirTerminator::CondBranch {
                    lhs,
                    rhs: JirExpr::ConstInt(bound),
                    cmp,
                    true_target,
                    false_target,
                } => {
                    let (sw_bid, def_bid, expected_high) = match cmp {
                        JirCmp::UnsignedGt if *bound >= 0 => (*false_target, *true_target, *bound),
                        JirCmp::UnsignedGe if *bound > 0 => {
                            (*false_target, *true_target, *bound - 1)
                        }
                        JirCmp::UnsignedLe if *bound >= 0 => (*true_target, *false_target, *bound),
                        JirCmp::UnsignedLt if *bound > 0 => {
                            (*true_target, *false_target, *bound - 1)
                        }
                        _ => continue,
                    };
                    if try_sigs.get(&blk.get_id()) != try_sigs.get(&sw_bid) {
                        continue;
                    }
                    let Some(&sw_idx) = id_to_idx.get(&sw_bid) else {
                        continue;
                    };
                    let sw_blk = &blocks[sw_idx];
                    if !sw_blk.get_stmts().is_empty() {
                        continue;
                    }
                    if let JirTerminator::TableSwitch {
                        index,
                        low: 0,
                        high,
                        targets,
                        default_target,
                    } = sw_blk.get_terminator()
                        && *high == expected_high
                        && *default_target == def_bid
                        && index == lhs
                    {
                        updates.push((
                            bi,
                            JirTerminator::TableSwitch {
                                index: index.clone(),
                                low: 0,
                                high: *high,
                                targets: targets.clone(),
                                default_target: def_bid,
                            },
                        ));
                    }
                }
                JirTerminator::TableSwitch {
                    index:
                        JirExpr::Binary {
                            op: BinaryOp::Sub,
                            lhs,
                            rhs,
                            ..
                        },
                    low: 0,
                    high,
                    targets,
                    default_target,
                } => {
                    if let JirExpr::ConstInt(k) = rhs.as_ref()
                        && *k > 0
                        && *high >= 0
                        && let Some(new_high) = k.checked_add(*high)
                    {
                        updates.push((
                            bi,
                            JirTerminator::TableSwitch {
                                index: (**lhs).clone(),
                                low: *k,
                                high: new_high,
                                targets: targets.clone(),
                                default_target: *default_target,
                            },
                        ));
                    }
                }
                _ => {}
            }
        }

        let count = updates.len();
        for (bi, term) in updates {
            method.get_blocks_mut()[bi].set_terminator(term);
        }
        count
    }

    fn merge_single_pred_blocks(method: &mut JirMethod) -> usize {
        let n = method.get_blocks().len();
        if n <= 1 {
            return 0;
        }
        let entry_id = method.get_blocks()[0].get_id();
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();
        let try_sigs = Self::build_try_signatures(method);
        let pred_counts = Self::compute_pred_counts(method.get_blocks());
        let id_to_idx: HashMap<BlockId, usize> = method
            .get_blocks()
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();

        let mut removed = vec![false; n];
        let mut removed_ids: HashSet<BlockId> = HashSet::new();
        let mut total_merged = 0usize;
        let blocks = method.get_blocks_mut();

        for ai in 0..n {
            if removed[ai] {
                continue;
            }
            let a_id = blocks[ai].get_id();
            let a_sig = try_sigs.get(&a_id);
            let mut a_has_diag = blocks[ai]
                .get_stmts()
                .iter()
                .any(|s| matches!(s, JirStmt::DiagnosticStub { .. }));

            while !a_has_diag {
                let b_id = match blocks[ai].get_terminator() {
                    JirTerminator::Goto(target) => *target,
                    _ => break,
                };
                if b_id == a_id || b_id == entry_id || handler_targets.contains(&b_id) {
                    break;
                }
                if pred_counts.get(&b_id).copied().unwrap_or(0) != 1 {
                    break;
                }
                if try_sigs.get(&b_id) != a_sig {
                    break;
                }
                let Some(&bi) = id_to_idx.get(&b_id) else {
                    break;
                };
                if bi == ai || removed[bi] {
                    break;
                }
                let b_stmts = std::mem::take(blocks[bi].get_stmts_mut());
                let b_term = blocks[bi].get_terminator().clone();
                if b_stmts
                    .iter()
                    .any(|s| matches!(s, JirStmt::DiagnosticStub { .. }))
                {
                    a_has_diag = true;
                }
                blocks[ai].get_stmts_mut().extend(b_stmts);
                blocks[ai].set_terminator(b_term);
                removed[bi] = true;
                removed_ids.insert(b_id);
                total_merged += 1;
            }
        }

        if total_merged > 0 {
            let mut idx = 0usize;
            method.get_blocks_mut().retain(|_| {
                let keep = !removed[idx];
                idx += 1;
                keep
            });
            method
                .get_exception_handlers_mut()
                .retain(|h| !removed_ids.contains(&h.get_try_block()));
        }
        total_merged
    }

    fn recover_typed_exception_handlers(method: &mut JirMethod) -> bool {
        if method.get_exception_handlers().is_empty() {
            return false;
        }
        let blocks = method.get_blocks();
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();

        let protected: HashSet<_> = method
            .get_exception_handlers()
            .iter()
            .map(JirExceptionHandler::get_try_block)
            .collect();
        let mut catch_local_updates: HashMap<BlockId, LocalId> = HashMap::new();
        let mut new_handlers: Vec<JirExceptionHandler> = Vec::new();
        let mut changed = false;

        for eh in method.get_exception_handlers() {
            if eh.get_catch_type().is_some() {
                new_handlers.push(eh.clone());
                continue;
            }
            let h_id = eh.get_handler_block();
            let Some(&h_idx) = id_to_idx.get(&h_id) else {
                new_handlers.push(eh.clone());
                continue;
            };
            let Some(ex_loc) = blocks[h_idx].get_exception_catch_local() else {
                new_handlers.push(eh.clone());
                continue;
            };

            let mut chain: Vec<(Option<String>, BlockId)> = Vec::new();
            let mut visited: HashSet<BlockId> = HashSet::new();
            let mut cur_id = h_id;
            let mut ok = false;

            for _ in 0..16 {
                if !visited.insert(cur_id) {
                    break;
                }
                let Some(&cidx) = id_to_idx.get(&cur_id) else {
                    break;
                };
                let cblk = &blocks[cidx];
                // A handler can start with a separate exception-store pad
                // before the type dispatch shared with an explicit throw.
                if cblk.get_stmts().is_empty()
                    && let JirTerminator::Goto(next) = cblk.get_terminator()
                {
                    cur_id = *next;
                    continue;
                }
                if protected.contains(&cur_id) && cblk.get_stmts().is_empty() {
                    break;
                }
                if !cblk.get_stmts().is_empty() {
                    if !chain.is_empty() {
                        chain.push((None, cur_id));
                        ok = true;
                    }
                    break;
                }
                if let JirTerminator::Rethrow(JirExpr::Local(rloc, _)) = cblk.get_terminator() {
                    if *rloc == ex_loc && !chain.is_empty() {
                        ok = true;
                    }
                    break;
                }
                if let Some((cls, match_t, mismatch_t)) =
                    Self::match_instanceof_branch(cblk.get_terminator(), ex_loc)
                {
                    chain.push((Some(cls), match_t));
                    cur_id = Self::follow_empty_goto(mismatch_t, blocks, &id_to_idx);
                    continue;
                }
                if !chain.is_empty() {
                    chain.push((None, cur_id));
                    ok = true;
                }
                break;
            }

            if !ok || chain.is_empty() {
                new_handlers.push(eh.clone());
                continue;
            }

            let conflict = chain.iter().any(|(_, target)| {
                let existing = id_to_idx
                    .get(target)
                    .and_then(|&ti| blocks[ti].get_exception_catch_local());
                let pending = catch_local_updates.get(target).copied();
                (existing.is_some() && existing != Some(ex_loc))
                    || (pending.is_some() && pending != Some(ex_loc))
            });
            if conflict {
                new_handlers.push(eh.clone());
                continue;
            }

            for (ct, target) in chain {
                catch_local_updates.insert(target, ex_loc);
                new_handlers.push(JirExceptionHandler::new(eh.get_try_block(), target, ct));
            }
            changed = true;
        }

        if !changed {
            return false;
        }
        for blk in method.get_blocks_mut() {
            if let Some(&ex_loc) = catch_local_updates.get(&blk.get_id()) {
                blk.set_exception_catch_local(Some(ex_loc));
            }
        }
        let mut deduped: Vec<JirExceptionHandler> = Vec::with_capacity(new_handlers.len());
        let mut seen_h: HashSet<(BlockId, BlockId, Option<String>)> =
            HashSet::with_capacity(new_handlers.len());
        for h in new_handlers {
            let key = (
                h.get_try_block(),
                h.get_handler_block(),
                h.get_catch_type().map(|s| s.to_string()),
            );
            if seen_h.insert(key) {
                deduped.push(h);
            }
        }
        *method.get_exception_handlers_mut() = deduped;
        true
    }

    fn prune_noop_rethrow_handlers(method: &mut JirMethod) -> bool {
        if method.get_exception_handlers().is_empty() {
            return false;
        }
        let blocks = method.get_blocks();
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();

        let mut last_handler_idx_by_try: HashMap<BlockId, usize> = HashMap::new();
        for (idx, h) in method.get_exception_handlers().iter().enumerate() {
            last_handler_idx_by_try.insert(h.get_try_block(), idx);
        }

        let mut remove_indices: HashSet<usize> = HashSet::new();
        for (idx, h) in method.get_exception_handlers().iter().enumerate() {
            if h.get_catch_type().is_some() {
                continue;
            }
            if last_handler_idx_by_try.get(&h.get_try_block()) != Some(&idx) {
                continue;
            }
            if Self::is_noop_rethrow_handler(h.get_handler_block(), blocks, &id_to_idx) {
                remove_indices.insert(idx);
            }
        }
        if remove_indices.is_empty() {
            return false;
        }
        let mut idx = 0usize;
        method.get_exception_handlers_mut().retain(|_| {
            let keep = !remove_indices.contains(&idx);
            idx += 1;
            keep
        });
        true
    }

    fn is_noop_rethrow_handler(
        h_bid: BlockId,
        blocks: &[JirBlock],
        id_to_idx: &HashMap<BlockId, usize>,
    ) -> bool {
        let Some(&h_idx) = id_to_idx.get(&h_bid) else {
            return false;
        };
        let Some(ex_loc) = blocks[h_idx].get_exception_catch_local() else {
            return false;
        };
        let mut cur_id = h_bid;
        let mut cur_ex = ex_loc;
        for _ in 0..4 {
            let Some(&idx) = id_to_idx.get(&cur_id) else {
                return false;
            };
            let blk = &blocks[idx];
            for stmt in blk.get_stmts() {
                match stmt {
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::Local(src, _),
                    } if *src == cur_ex => {
                        cur_ex = *dst;
                    }
                    JirStmt::Assign { expr, .. }
                        if Self::is_side_effect_and_trap_free_expr(expr) => {}
                    _ => return false,
                }
            }
            match blk.get_terminator() {
                JirTerminator::Rethrow(JirExpr::Local(rloc, _)) => return *rloc == cur_ex,
                JirTerminator::Goto(next) if *next != cur_id => cur_id = *next,
                _ => return false,
            }
        }
        false
    }

    fn bridge_typed_try_gaps(method: &mut JirMethod) -> bool {
        if method.get_exception_handlers().is_empty() {
            return false;
        }
        let blocks = method.get_blocks();
        let try_sigs = Self::build_try_signatures(method);
        let pred_counts = Self::compute_pred_counts(blocks);
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();

        let mut additions: Vec<JirExceptionHandler> = Vec::new();
        for blk in blocks {
            let prev_id = blk.get_id();
            let Some(prev_sig) = try_sigs.get(&prev_id) else {
                continue;
            };
            let safe_checked_sig = prev_sig.iter().all(|(_, ct)| {
                ct.as_deref().is_some_and(|c| {
                    !Self::class_may_match_npe(c)
                        && !matches!(
                            c,
                            "java/lang/ClassCastException"
                                | "java/lang/ArrayIndexOutOfBoundsException"
                                | "java/lang/IndexOutOfBoundsException"
                                | "java/lang/ArrayStoreException"
                                | "java/lang/ArithmeticException"
                                | "java/lang/NegativeArraySizeException"
                                | "java/lang/Error"
                                | "java/lang/VirtualMachineError"
                        )
                })
            });
            if !safe_checked_sig {
                continue;
            }
            let JirTerminator::Goto(mid_id) = blk.get_terminator() else {
                continue;
            };
            if try_sigs.contains_key(mid_id)
                || handler_targets.contains(mid_id)
                || pred_counts.get(mid_id).copied().unwrap_or(0) != 1
            {
                continue;
            }
            let Some(&mid_idx) = id_to_idx.get(mid_id) else {
                continue;
            };
            let mid_blk = &blocks[mid_idx];
            let JirTerminator::Goto(next_id) = mid_blk.get_terminator() else {
                continue;
            };
            if try_sigs.get(next_id) != Some(prev_sig) {
                continue;
            }
            let can_only_runtime_trap = mid_blk.get_stmts().iter().all(|s| match s {
                JirStmt::Assign { expr, .. } => Self::expr_cannot_throw_checked(expr),
                _ => false,
            });
            if !can_only_runtime_trap {
                continue;
            }
            for (hb, ct) in prev_sig {
                additions.push(JirExceptionHandler::new(*mid_id, *hb, ct.clone()));
            }
        }
        if additions.is_empty() {
            return false;
        }
        let mut existing_h: HashSet<(BlockId, BlockId, Option<String>)> = method
            .get_exception_handlers()
            .iter()
            .map(|h| {
                (
                    h.get_try_block(),
                    h.get_handler_block(),
                    h.get_catch_type().map(|s| s.to_string()),
                )
            })
            .collect();
        for h in additions {
            let key = (
                h.get_try_block(),
                h.get_handler_block(),
                h.get_catch_type().map(|s| s.to_string()),
            );
            if existing_h.insert(key) {
                method.get_exception_handlers_mut().push(h);
            }
        }
        true
    }

    fn expr_cannot_throw_checked(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::Local(_, _)
            | JirExpr::ConstInt(_)
            | JirExpr::ConstLong(_)
            | JirExpr::ConstFloat(_)
            | JirExpr::ConstDouble(_)
            | JirExpr::ConstNull
            | JirExpr::ConstString(_)
            | JirExpr::ConstClass(_)
            | JirExpr::LoadStatic { .. } => true,
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::Unary {
                operand: object, ..
            }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::InstanceOf { expr: object, .. } => Self::expr_cannot_throw_checked(object),
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::expr_cannot_throw_checked(lhs) && Self::expr_cannot_throw_checked(rhs)
            }
            _ => false,
        }
    }

    fn extend_try_over_trap_free_post_region(method: &mut JirMethod) -> bool {
        if method.get_exception_handlers().is_empty() {
            return false;
        }
        let blocks = method.get_blocks();
        let entry_id = blocks[0].get_id();
        let try_sigs = Self::build_try_signatures(method);
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();

        let mut normal_preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
        for blk in blocks {
            for t in blk.get_terminator().targets() {
                let entry = normal_preds.entry(t).or_default();
                if !entry.contains(&blk.get_id()) {
                    entry.push(blk.get_id());
                }
            }
        }

        let mut sig_groups: Vec<(Vec<CatchClause>, Vec<BlockId>)> = Vec::new();
        for (tb, sig) in &try_sigs {
            if let Some((_, list)) = sig_groups.iter_mut().find(|(s, _)| s == sig) {
                list.push(*tb);
            } else {
                sig_groups.push((sig.clone(), vec![*tb]));
            }
        }

        let mut additions: Vec<JirExceptionHandler> = Vec::new();
        let mut already_added: HashSet<BlockId> = HashSet::new();

        for (sig, try_list) in sig_groups {
            if sig.len() != 1 {
                continue;
            }
            let h_id = sig[0].0;
            let Some(&h_idx) = id_to_idx.get(&h_id) else {
                continue;
            };
            let JirTerminator::Goto(merge_id) = blocks[h_idx].get_terminator() else {
                continue;
            };
            let merge_id = *merge_id;
            if merge_id == h_id || try_list.contains(&merge_id) {
                continue;
            }

            let try_set: HashSet<BlockId> = try_list.iter().copied().collect();
            let mut region: HashSet<BlockId> = HashSet::new();
            let mut queue: VecDeque<BlockId> = VecDeque::new();
            for &tb in &try_list {
                if let Some(&ti) = id_to_idx.get(&tb) {
                    for s in blocks[ti].get_terminator().targets() {
                        if s != merge_id && !try_set.contains(&s) && region.insert(s) {
                            queue.push_back(s);
                        }
                    }
                }
            }
            if region.is_empty() {
                continue;
            }

            let mut valid = true;
            while let Some(cur) = queue.pop_front() {
                if region.len() > 12
                    || cur == entry_id
                    || cur == h_id
                    || handler_targets.contains(&cur)
                {
                    valid = false;
                    break;
                }
                if try_sigs.contains_key(&cur) || already_added.contains(&cur) {
                    valid = false;
                    break;
                }
                let Some(&ci) = id_to_idx.get(&cur) else {
                    valid = false;
                    break;
                };
                let cblk = &blocks[ci];
                if cblk.get_exception_catch_local().is_some() {
                    valid = false;
                    break;
                }
                let Some(preds) = normal_preds.get(&cur) else {
                    valid = false;
                    break;
                };
                if !preds
                    .iter()
                    .all(|p| try_set.contains(p) || region.contains(p))
                {
                    valid = false;
                    break;
                }
                if !Self::block_is_strictly_non_throwing(cblk, preds, blocks, &id_to_idx) {
                    valid = false;
                    break;
                }
                let targets = cblk.get_terminator().targets();
                if targets.is_empty() {
                    valid = false;
                    break;
                }
                for s in targets {
                    if s == merge_id {
                        continue;
                    }
                    if try_set.contains(&s) {
                        valid = false;
                        break;
                    }
                    if region.insert(s) {
                        queue.push_back(s);
                    }
                }
                if !valid {
                    break;
                }
            }

            if valid && !region.is_empty() {
                for r_bid in region {
                    already_added.insert(r_bid);
                    for (hb, ct) in &sig {
                        additions.push(JirExceptionHandler::new(r_bid, *hb, ct.clone()));
                    }
                }
            }
        }

        if additions.is_empty() {
            return false;
        }
        let mut existing_h: HashSet<(BlockId, BlockId, Option<String>)> = method
            .get_exception_handlers()
            .iter()
            .map(|h| {
                (
                    h.get_try_block(),
                    h.get_handler_block(),
                    h.get_catch_type().map(|s| s.to_string()),
                )
            })
            .collect();
        for h in additions {
            let key = (
                h.get_try_block(),
                h.get_handler_block(),
                h.get_catch_type().map(|s| s.to_string()),
            );
            if existing_h.insert(key) {
                method.get_exception_handlers_mut().push(h);
            }
        }
        true
    }

    fn block_is_strictly_non_throwing(
        blk: &JirBlock,
        preds: &[BlockId],
        blocks: &[JirBlock],
        id_to_idx: &HashMap<BlockId, usize>,
    ) -> bool {
        let mut guarded_casts: HashSet<(LocalId, String)> = HashSet::new();
        if preds.len() == 1
            && let Some(&pi) = id_to_idx.get(&preds[0])
        {
            let pblk = &blocks[pi];
            if let JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } = pblk.get_terminator()
            {
                let matched = match (lhs, rhs) {
                    (JirExpr::InstanceOf { expr, class_name }, JirExpr::ConstInt(c))
                    | (JirExpr::ConstInt(c), JirExpr::InstanceOf { expr, class_name }) => {
                        if let JirExpr::Local(id, _) = expr.as_ref() {
                            let t_branch = match (*c, *cmp) {
                                (1, JirCmp::Eq) | (0, JirCmp::Ne) => Some(*true_target),
                                (1, JirCmp::Ne) | (0, JirCmp::Eq) => Some(*false_target),
                                _ => None,
                            };
                            if t_branch == Some(blk.get_id()) {
                                Some((*id, class_name.clone()))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(pair) = matched {
                    guarded_casts.insert(pair);
                }
            }
        }

        for stmt in blk.get_stmts() {
            match stmt {
                JirStmt::Assign { dst, expr } => {
                    let ok = Self::expr_is_strictly_non_throwing(expr, &guarded_casts);
                    if !ok {
                        return false;
                    }
                    guarded_casts.retain(|(id, _)| id != dst);
                }
                _ => return false,
            }
        }

        match blk.get_terminator() {
            JirTerminator::Goto(_) => true,
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::expr_is_strictly_non_throwing(lhs, &guarded_casts)
                    && Self::expr_is_strictly_non_throwing(rhs, &guarded_casts)
            }
            _ => false,
        }
    }

    fn expr_is_strictly_non_throwing(
        expr: &JirExpr,
        guarded_casts: &HashSet<(LocalId, String)>,
    ) -> bool {
        match expr {
            JirExpr::InstanceOf { expr: inner, .. } => {
                Self::expr_is_strictly_non_throwing(inner, guarded_casts)
            }
            JirExpr::CheckCast {
                expr: inner,
                class_name,
                ..
            } => {
                matches!(
                    inner.as_ref(),
                    JirExpr::Local(id, _) if guarded_casts.contains(&(*id, class_name.clone()))
                )
            }
            JirExpr::Unary { operand, .. } => {
                Self::expr_is_strictly_non_throwing(operand, guarded_casts)
            }
            JirExpr::Binary { op, lhs, rhs, .. } => {
                !matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    && Self::expr_is_strictly_non_throwing(lhs, guarded_casts)
                    && Self::expr_is_strictly_non_throwing(rhs, guarded_casts)
            }
            _ => Self::is_side_effect_and_trap_free_expr(expr),
        }
    }

    fn match_instanceof_branch(
        term: &JirTerminator,
        ex_loc: LocalId,
    ) -> Option<(String, BlockId, BlockId)> {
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
        let (cls, const_val) = match (lhs, rhs) {
            (JirExpr::InstanceOf { expr, class_name }, JirExpr::ConstInt(c)) if matches!(expr.as_ref(), JirExpr::Local(id, _) if *id == ex_loc) => {
                (class_name.clone(), *c)
            }
            (JirExpr::ConstInt(c), JirExpr::InstanceOf { expr, class_name }) if matches!(expr.as_ref(), JirExpr::Local(id, _) if *id == ex_loc) => {
                (class_name.clone(), *c)
            }
            _ => return None,
        };
        match (const_val, cmp) {
            (1, JirCmp::Eq) | (0, JirCmp::Ne) => Some((cls, *true_target, *false_target)),
            (1, JirCmp::Ne) | (0, JirCmp::Eq) => Some((cls, *false_target, *true_target)),
            _ => None,
        }
    }

    fn follow_empty_goto(
        mut id: BlockId,
        blocks: &[JirBlock],
        id_to_idx: &HashMap<BlockId, usize>,
    ) -> BlockId {
        for _ in 0..8 {
            let Some(&idx) = id_to_idx.get(&id) else {
                break;
            };
            let blk = &blocks[idx];
            if blk.get_stmts().is_empty()
                && let JirTerminator::Goto(next) = blk.get_terminator()
                && *next != id
            {
                id = *next;
                continue;
            }
            break;
        }
        id
    }

    fn deduplicate_identical_blocks(method: &mut JirMethod) -> usize {
        let blocks = method.get_blocks();
        if blocks.len() <= 2 {
            return 0;
        }
        let try_sigs = Self::build_try_signatures(method);
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();
        let mut buckets: HashMap<_, Vec<usize>> = HashMap::new();
        for (i, blk) in blocks.iter().enumerate().skip(1) {
            if blk
                .get_stmts()
                .iter()
                .any(|s| matches!(s, JirStmt::DiagnosticStub { .. }))
            {
                continue;
            }
            let is_handler = blk.get_exception_catch_local().is_some()
                || handler_targets.contains(&blk.get_id());
            if is_handler {
                let is_catch_trampoline =
                    matches!(
                        blk.get_terminator(),
                        JirTerminator::Rethrow(_) | JirTerminator::ThrowNew { .. }
                    ) || (matches!(blk.get_terminator(), JirTerminator::Goto(_))
                        && blk.get_exception_catch_local().is_some_and(|cl| {
                            blk.get_stmts().len() <= 1
                                && blk.get_stmts().iter().all(|s| match s {
                                    JirStmt::Assign {
                                        expr: JirExpr::Local(id, _),
                                        ..
                                    } => *id == cl,
                                    JirStmt::Assign {
                                        expr: JirExpr::CheckCast { expr, .. },
                                        ..
                                    } => {
                                        matches!(expr.as_ref(), JirExpr::Local(id, _) if *id == cl)
                                    }
                                    _ => false,
                                })
                        }));
                if !is_catch_trampoline {
                    continue;
                }
            } else if blk.get_stmts().len() <= 1
                && (matches!(blk.get_terminator(), JirTerminator::ThrowNew { .. })
                    || (matches!(blk.get_terminator(), JirTerminator::Goto(_))
                        && matches!(blk.get_stmts().first(), None | Some(JirStmt::Assign { .. }))))
            {
                continue;
            }
            let ttag = Self::terminator_tag(blk.get_terminator());
            let key = (
                try_sigs.get(&blk.get_id()),
                blk.get_exception_catch_local(),
                blk.get_stmts().len(),
                ttag,
            );
            buckets.entry(key).or_default().push(i);
        }

        let mut remap: HashMap<BlockId, BlockId> = HashMap::new();
        for indices in buckets.values() {
            if indices.len() < 2 || indices.len() > 64 {
                continue;
            }
            let mut reps: Vec<usize> = Vec::new();
            for &bi in indices {
                let b = &blocks[bi];
                if let Some(&ri) = reps.iter().find(|&&ri| {
                    let r = &blocks[ri];
                    r.get_stmts() == b.get_stmts() && r.get_terminator() == b.get_terminator()
                }) {
                    remap.insert(b.get_id(), blocks[ri].get_id());
                } else {
                    reps.push(bi);
                }
            }
        }

        if remap.is_empty() {
            return 0;
        }
        let count = remap.len();
        for blk in method.get_blocks_mut() {
            let mut term = blk.get_terminator().clone();
            Self::remap_terminator_targets(&mut term, &remap);
            blk.set_terminator(term);
        }
        let mut new_handlers: Vec<JirExceptionHandler> = Vec::new();
        let mut seen_h: HashSet<(BlockId, BlockId, Option<String>)> = HashSet::new();
        for h in method.get_exception_handlers() {
            if remap.contains_key(&h.get_try_block()) {
                continue;
            }
            let nh = remap
                .get(&h.get_handler_block())
                .copied()
                .unwrap_or(h.get_handler_block());
            let ct = h.get_catch_type().map(|s| s.to_string());
            let key = (h.get_try_block(), nh, ct.clone());
            if seen_h.insert(key) {
                new_handlers.push(JirExceptionHandler::new(h.get_try_block(), nh, ct));
            }
        }
        *method.get_exception_handlers_mut() = new_handlers;
        count
    }

    fn merge_common_tails(method: &mut JirMethod) -> usize {
        let blocks = method.get_blocks();
        if blocks.len() <= 2 {
            return 0;
        }
        let try_sigs = Self::build_try_signatures(method);
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();
        let mut switch_targets: HashSet<BlockId> = HashSet::new();
        for blk in blocks {
            match blk.get_terminator() {
                JirTerminator::TableSwitch {
                    targets,
                    default_target,
                    ..
                } => {
                    switch_targets.insert(*default_target);
                    switch_targets.extend(targets.iter().copied());
                }
                JirTerminator::LookupSwitch {
                    cases,
                    default_target,
                    ..
                } => {
                    switch_targets.insert(*default_target);
                    for &(_, t) in cases {
                        switch_targets.insert(t);
                    }
                }
                _ => {}
            }
        }

        let mut buckets: HashMap<(Option<Vec<CatchClause>>, u8), Vec<usize>> = HashMap::new();
        for (i, blk) in blocks.iter().enumerate().skip(1) {
            if blk.get_stmts().is_empty()
                || blk.get_exception_catch_local().is_some()
                || handler_targets.contains(&blk.get_id())
                || switch_targets.contains(&blk.get_id())
                || blk
                    .get_stmts()
                    .iter()
                    .any(|s| matches!(s, JirStmt::DiagnosticStub { .. }))
            {
                continue;
            }
            let ttag = match blk.get_terminator() {
                JirTerminator::Return(_) => 1,
                JirTerminator::Goto(_) => 2,
                _ => continue,
            };
            buckets
                .entry((try_sigs.get(&blk.get_id()).cloned(), ttag))
                .or_default()
                .push(i);
        }

        let mut chosen: Option<(Vec<usize>, usize, Option<Vec<CatchClause>>)> = None;
        for ((sig_opt, _), indices) in buckets {
            if indices.len() < 2 || indices.len() > 32 {
                continue;
            }
            let mut best_k = 0usize;
            let mut best_group: Vec<usize> = Vec::new();
            for a_pos in 0..indices.len() {
                let ai = indices[a_pos];
                let a = &blocks[ai];
                for &bi in &indices[a_pos + 1..] {
                    let b = &blocks[bi];
                    if a.get_terminator() != b.get_terminator() {
                        continue;
                    }
                    let k = Self::common_suffix_len(a.get_stmts(), b.get_stmts());
                    if k == 0 {
                        continue;
                    }
                    if k == a.get_stmts().len() && k == b.get_stmts().len() {
                        continue;
                    }
                    let worthy = k >= 2
                        || matches!(
                            a.get_stmts()[a.get_stmts().len() - 1],
                            JirStmt::Invoke { .. }
                                | JirStmt::StoreField { .. }
                                | JirStmt::StoreStatic { .. }
                                | JirStmt::StoreArray { .. }
                        );
                    if !worthy || k <= best_k {
                        continue;
                    }
                    let suffix = &a.get_stmts()[a.get_stmts().len() - k..];
                    let mut group = Vec::new();
                    for &ci in &indices {
                        let c = &blocks[ci];
                        if c.get_terminator() == a.get_terminator()
                            && c.get_stmts().len() >= k
                            && &c.get_stmts()[c.get_stmts().len() - k..] == suffix
                        {
                            group.push(ci);
                        }
                    }
                    if group.len() >= 2 && group.iter().any(|&ci| blocks[ci].get_stmts().len() > k)
                    {
                        best_k = k;
                        best_group = group;
                    }
                }
            }
            if best_k > 0 {
                chosen = Some((best_group, best_k, sig_opt));
                break;
            }
        }

        let Some((group, k, sig_opt)) = chosen else {
            return 0;
        };

        let exact_match_idx = group
            .iter()
            .copied()
            .find(|&ci| method.get_blocks()[ci].get_stmts().len() == k);
        let tail_id = if let Some(ei) = exact_match_idx {
            let tid = method.get_blocks()[ei].get_id();
            for &ci in &group {
                if ci == ei {
                    continue;
                }
                let blk = &mut method.get_blocks_mut()[ci];
                let new_len = blk.get_stmts().len() - k;
                blk.get_stmts_mut().truncate(new_len);
                blk.set_terminator(JirTerminator::Goto(tid));
            }
            tid
        } else {
            let max_id = method
                .get_blocks()
                .iter()
                .map(|b| b.get_id().0)
                .max()
                .unwrap_or(0);
            let tid = BlockId(max_id + 1);
            let first = &method.get_blocks()[group[0]];
            let tail_stmts = first.get_stmts()[first.get_stmts().len() - k..].to_vec();
            let tail_term = first.get_terminator().clone();
            let tail_va = first.get_source_va();
            for &ci in &group {
                let blk = &mut method.get_blocks_mut()[ci];
                let new_len = blk.get_stmts().len() - k;
                blk.get_stmts_mut().truncate(new_len);
                blk.set_terminator(JirTerminator::Goto(tid));
            }
            method
                .get_blocks_mut()
                .push(JirBlock::new(tid, tail_va, tail_stmts, tail_term));
            if let Some(sig) = sig_opt {
                for (hb, ct) in sig {
                    method
                        .get_exception_handlers_mut()
                        .push(JirExceptionHandler::new(tid, hb, ct));
                }
            }
            tid
        };
        let _ = tail_id;
        1
    }

    fn common_suffix_len(a: &[JirStmt], b: &[JirStmt]) -> usize {
        let mut k = 0usize;
        let max = a.len().min(b.len());
        while k < max && a[a.len() - 1 - k] == b[b.len() - 1 - k] {
            k += 1;
        }
        k
    }

    fn terminator_tag(term: &JirTerminator) -> u8 {
        match term {
            JirTerminator::Goto(_) => 1,
            JirTerminator::CondBranch { .. } => 2,
            JirTerminator::TableSwitch { .. } => 3,
            JirTerminator::LookupSwitch { .. } => 4,
            JirTerminator::Return(None) => 5,
            JirTerminator::Return(Some(_)) => 6,
            JirTerminator::ThrowNew { .. } => 7,
            JirTerminator::Rethrow(_) => 8,
        }
    }

    fn prune_unreachable_blocks(method: &mut JirMethod) {
        let blocks = method.get_blocks();
        if blocks.is_empty() {
            return;
        }
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let mut ex_by_try: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
        for eh in method.get_exception_handlers() {
            ex_by_try
                .entry(eh.get_try_block())
                .or_default()
                .push(eh.get_handler_block());
        }

        let mut reachable: HashSet<BlockId> = HashSet::new();
        let mut queue: VecDeque<BlockId> = VecDeque::new();
        let entry = blocks[0].get_id();
        reachable.insert(entry);
        queue.push_back(entry);

        while let Some(bid) = queue.pop_front() {
            let Some(&idx) = id_to_idx.get(&bid) else {
                continue;
            };
            for succ in blocks[idx].get_terminator().targets() {
                if reachable.insert(succ) {
                    queue.push_back(succ);
                }
            }
            if let Some(handlers) = ex_by_try.get(&bid) {
                for &h in handlers {
                    if reachable.insert(h) {
                        queue.push_back(h);
                    }
                }
            }
        }

        method
            .get_blocks_mut()
            .retain(|b| reachable.contains(&b.get_id()));
        method.get_exception_handlers_mut().retain(|h| {
            reachable.contains(&h.get_try_block()) && reachable.contains(&h.get_handler_block())
        });
    }

    fn structure_and_detect_loops(method: &mut JirMethod, final_layout: bool) -> usize {
        Self::prune_unreachable_blocks(method);
        let n = method.get_blocks().len();
        if n == 0 {
            method.set_loops(Vec::new());
            return 0;
        }

        let id_to_idx: HashMap<BlockId, usize> = method
            .get_blocks()
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();

        let mut normal_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut all_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut normal_preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut all_preds: Vec<Vec<usize>> = vec![Vec::new(); n];

        for (i, blk) in method.get_blocks().iter().enumerate() {
            for t in blk.get_terminator().targets() {
                if let Some(&ti) = id_to_idx.get(&t) {
                    if !normal_succs[i].contains(&ti) {
                        normal_succs[i].push(ti);
                        normal_preds[ti].push(i);
                    }
                    if !all_succs[i].contains(&ti) {
                        all_succs[i].push(ti);
                        all_preds[ti].push(i);
                    }
                }
            }
        }

        let mut handler_indices: HashSet<usize> = HashSet::new();
        for eh in method.get_exception_handlers() {
            if let (Some(&ti), Some(&hi)) = (
                id_to_idx.get(&eh.get_try_block()),
                id_to_idx.get(&eh.get_handler_block()),
            ) {
                handler_indices.insert(hi);
                if !all_succs[ti].contains(&hi) {
                    all_succs[ti].push(hi);
                    all_preds[hi].push(ti);
                }
            }
        }

        let idom = Self::compute_dominators(n, &all_succs, &all_preds);

        let mut loop_bodies: BTreeMap<usize, (BTreeSet<usize>, BTreeSet<usize>)> = BTreeMap::new();
        for (u, succs) in normal_succs.iter().enumerate() {
            for &h in succs {
                if Self::dominates(h, u, &idom) {
                    let entry = loop_bodies
                        .entry(h)
                        .or_insert_with(|| (BTreeSet::new(), BTreeSet::new()));
                    entry.0.insert(u);
                    entry.1.insert(h);
                    let mut stack = Vec::new();
                    if entry.1.insert(u) {
                        stack.push(u);
                    }
                    while let Some(cur) = stack.pop() {
                        for &p in &normal_preds[cur] {
                            if entry.1.insert(p) {
                                stack.push(p);
                            }
                        }
                    }
                }
            }
        }

        let mut block_loop_header: HashMap<usize, usize> = HashMap::new();
        let mut loop_list: Vec<(usize, BTreeSet<usize>, BTreeSet<usize>)> = loop_bodies
            .into_iter()
            .map(|(h, (latches, body))| (h, latches, body))
            .collect();
        loop_list.sort_by_key(|(_, _, body)| body.len());
        Self::simplify_unsigned_loop_bounds(
            method,
            &loop_list,
            &normal_preds,
            &handler_indices,
            &id_to_idx,
        );
        for (h, _, body) in &loop_list {
            for &b in body {
                block_loop_header.entry(b).or_insert(*h);
            }
        }

        let merging_handlers: HashSet<usize> = handler_indices
            .iter()
            .copied()
            .filter(|&hi| {
                !matches!(
                    method.get_blocks()[hi].get_terminator(),
                    JirTerminator::Return(_)
                        | JirTerminator::ThrowNew { .. }
                        | JirTerminator::Rethrow(_)
                )
            })
            .collect();

        let early_throw_guards: HashSet<usize> = method
            .get_blocks()
            .iter()
            .enumerate()
            .filter(|(i, b)| {
                *i != 0
                    && !handler_indices.contains(i)
                    && (matches!(b.get_terminator(), JirTerminator::ThrowNew { .. })
                        || (final_layout
                            && matches!(
                                b.get_terminator(),
                                JirTerminator::Rethrow(_) | JirTerminator::Return(None)
                            )))
                    && b.get_stmts().len() <= 2
                    && all_preds[*i].len() == 1
                    && {
                        let p = all_preds[*i][0];
                        if final_layout
                            && matches!(
                                method.get_blocks()[p].get_terminator(),
                                JirTerminator::Goto(_)
                            )
                        {
                            return b.get_stmts().is_empty();
                        }
                        matches!(
                            method.get_blocks()[p].get_terminator(),
                            JirTerminator::CondBranch { .. }
                        ) && normal_succs[p].iter().any(|&s| {
                            // Even when both arms throw, one can be the
                            // fallthrough. Deferring both forces if + goto.
                            s != *i
                                && !handler_indices.contains(&s)
                                && (final_layout
                                    || !matches!(
                                        method.get_blocks()[s].get_terminator(),
                                        JirTerminator::ThrowNew { .. } | JirTerminator::Rethrow(_)
                                    ))
                        })
                    }
            })
            .map(|(i, _)| i)
            .collect();

        let cold_blocks: HashSet<usize> = method
            .get_blocks()
            .iter()
            .enumerate()
            .filter(|(i, b)| {
                !early_throw_guards.contains(i)
                    && ((handler_indices.contains(i) && !merging_handlers.contains(i))
                        || matches!(
                            b.get_terminator(),
                            JirTerminator::ThrowNew { .. } | JirTerminator::Rethrow(_)
                        ))
            })
            .map(|(i, _)| i)
            .collect();

        let mut layout_succs = normal_succs.clone();
        // Reverse postorder visits independent sibling handlers in the
        // opposite order. Schedule the first matching catch first.
        for eh in method.get_exception_handlers().iter().rev() {
            if let (Some(&ti), Some(&hi)) = (
                id_to_idx.get(&eh.get_try_block()),
                id_to_idx.get(&eh.get_handler_block()),
            ) && merging_handlers.contains(&hi)
                && !layout_succs[ti].contains(&hi)
            {
                layout_succs[ti].push(hi);
            }
        }

        let mut ordered_old_indices = Self::compute_structured_order(
            n,
            method.get_blocks(),
            &layout_succs,
            &all_succs,
            &block_loop_header,
            &cold_blocks,
            &merging_handlers,
            &early_throw_guards,
        );

        if final_layout && !method.get_exception_handlers().is_empty() {
            Self::group_try_blocks(method, &mut ordered_old_indices, &all_preds, &idom);
            Self::place_closed_catches(
                method,
                &mut ordered_old_indices,
                &all_preds,
                &normal_succs,
                &id_to_idx,
                &idom,
            );
            Self::place_local_handlers(method, &mut ordered_old_indices, &id_to_idx, &normal_preds);
            Self::separate_nested_catches(
                method,
                &mut ordered_old_indices,
                &id_to_idx,
                &handler_indices,
                &idom,
            );
        }

        let mut old_id_to_new_id: HashMap<BlockId, BlockId> = HashMap::with_capacity(n);
        let mut old_idx_to_new_id: HashMap<usize, BlockId> = HashMap::with_capacity(n);
        for (new_idx, &old_idx) in ordered_old_indices.iter().enumerate() {
            let old_id = method.get_blocks()[old_idx].get_id();
            let new_id = BlockId(new_idx as u32);
            old_id_to_new_id.insert(old_id, new_id);
            old_idx_to_new_id.insert(old_idx, new_id);
        }

        let mut loops_out: Vec<JirLoopInfo> = Vec::with_capacity(loop_list.len());
        for (h, latches, body) in &loop_list {
            let depth = loop_list
                .iter()
                .filter(|(oh, _, obody)| oh != h && obody.contains(h) && obody.len() > body.len())
                .count() as u32
                + 1;
            let mut exits_set: BTreeSet<BlockId> = BTreeSet::new();
            for &b in body {
                for &s in &normal_succs[b] {
                    if !body.contains(&s)
                        && let Some(&nid) = old_idx_to_new_id.get(&s)
                    {
                        exits_set.insert(nid);
                    }
                }
            }
            let new_header = old_idx_to_new_id[h];
            let new_latches: Vec<BlockId> = latches.iter().map(|l| old_idx_to_new_id[l]).collect();
            let mut new_body: Vec<BlockId> = body.iter().map(|b| old_idx_to_new_id[b]).collect();
            new_body.sort();
            loops_out.push(JirLoopInfo::new(
                new_header,
                new_latches,
                new_body,
                exits_set.into_iter().collect(),
                depth,
            ));
        }
        loops_out.sort_by_key(|l| l.get_header());

        let old_blocks = std::mem::take(method.get_blocks_mut());
        let mut indexed: Vec<Option<JirBlock>> = old_blocks.into_iter().map(Some).collect();
        let mut new_blocks = Vec::with_capacity(n);
        for (new_idx, &old_idx) in ordered_old_indices.iter().enumerate() {
            let mut blk = indexed[old_idx].take().unwrap();
            blk.set_id(BlockId(new_idx as u32));
            let mut term = blk.get_terminator().clone();
            Self::remap_terminator_targets(&mut term, &old_id_to_new_id);
            blk.set_terminator(term);
            new_blocks.push(blk);
        }
        *method.get_blocks_mut() = new_blocks;

        let new_handlers: Vec<JirExceptionHandler> = method
            .get_exception_handlers()
            .iter()
            .filter_map(|eh| {
                let nt = old_id_to_new_id.get(&eh.get_try_block()).copied()?;
                let nh = old_id_to_new_id.get(&eh.get_handler_block()).copied()?;
                Some(JirExceptionHandler::new(
                    nt,
                    nh,
                    eh.get_catch_type().map(|s| s.to_string()),
                ))
            })
            .collect();
        *method.get_exception_handlers_mut() = new_handlers;

        let loop_count = loops_out.len();
        method.set_loops(loops_out);
        loop_count
    }

    pub(crate) fn compute_dominators(
        n: usize,
        succs: &[Vec<usize>],
        preds: &[Vec<usize>],
    ) -> Vec<Option<usize>> {
        let mut visited = vec![false; n];
        let mut postorder = Vec::with_capacity(n);
        let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
        visited[0] = true;
        while let Some((u, ci)) = stack.pop() {
            if ci < succs[u].len() {
                stack.push((u, ci + 1));
                let v = succs[u][ci];
                if !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                postorder.push(u);
            }
        }
        postorder.reverse();
        let rpo = postorder;
        let mut rpo_num = vec![usize::MAX; n];
        for (pos, &b) in rpo.iter().enumerate() {
            rpo_num[b] = pos;
        }

        let mut idom: Vec<Option<usize>> = vec![None; n];
        idom[0] = Some(0);

        let mut changed = true;
        let mut rounds = 0usize;
        while changed && rounds < 64 {
            changed = false;
            rounds += 1;
            for &b in rpo.iter().skip(1) {
                let mut new_idom: Option<usize> = None;
                for &p in &preds[b] {
                    if idom[p].is_some() {
                        new_idom = match new_idom {
                            None => Some(p),
                            Some(cur) => Some(Self::intersect_dom(p, cur, &idom, &rpo_num)),
                        };
                    }
                }
                if new_idom.is_some() && idom[b] != new_idom {
                    idom[b] = new_idom;
                    changed = true;
                }
            }
        }
        idom
    }

    fn intersect_dom(
        mut b1: usize,
        mut b2: usize,
        idom: &[Option<usize>],
        rpo_num: &[usize],
    ) -> usize {
        let mut guard = 0usize;
        while b1 != b2 && guard < idom.len() + 2 {
            guard += 1;
            while rpo_num[b1] > rpo_num[b2] {
                b1 = idom[b1].unwrap_or(0);
            }
            while rpo_num[b2] > rpo_num[b1] {
                b2 = idom[b2].unwrap_or(0);
            }
        }
        b1
    }

    fn dominates(a: usize, mut b: usize, idom: &[Option<usize>]) -> bool {
        let mut guard = 0usize;
        while guard <= idom.len() {
            if b == a {
                return true;
            }
            let Some(parent) = idom[b] else {
                return false;
            };
            if parent == b {
                return false;
            }
            b = parent;
            guard += 1;
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_structured_order(
        n: usize,
        blocks: &[JirBlock],
        normal_succs: &[Vec<usize>],
        all_succs: &[Vec<usize>],
        block_loop_header: &HashMap<usize, usize>,
        cold_blocks: &HashSet<usize>,
        merging_handlers: &HashSet<usize>,
        early_throw_guards: &HashSet<usize>,
    ) -> Vec<usize> {
        let mut visited = vec![false; n];
        let mut hot_postorder = Vec::with_capacity(n);

        let mut stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
        let entry_children = Self::prioritize_children(
            0,
            blocks,
            &normal_succs[0],
            block_loop_header,
            cold_blocks,
            merging_handlers,
            early_throw_guards,
        );
        visited[0] = true;
        stack.push((0, entry_children, 0));

        while let Some((u, children, ci)) = stack.pop() {
            if ci < children.len() {
                let v = children[ci];
                stack.push((u, children, ci + 1));
                if !visited[v] && !cold_blocks.contains(&v) {
                    visited[v] = true;
                    let v_children = Self::prioritize_children(
                        v,
                        blocks,
                        &normal_succs[v],
                        block_loop_header,
                        cold_blocks,
                        merging_handlers,
                        early_throw_guards,
                    );
                    stack.push((v, v_children, 0));
                }
            } else {
                hot_postorder.push(u);
            }
        }

        hot_postorder.reverse();
        let mut order = hot_postorder;

        let mut cold_queue: VecDeque<usize> = VecDeque::new();
        for &u in &order {
            for &s in &all_succs[u] {
                if !visited[s] {
                    visited[s] = true;
                    cold_queue.push_back(s);
                }
            }
        }
        while let Some(c) = cold_queue.pop_front() {
            order.push(c);
            for &s in &all_succs[c] {
                if !visited[s] {
                    visited[s] = true;
                    cold_queue.push_back(s);
                }
            }
        }
        for (i, seen) in visited.iter().enumerate() {
            if !seen {
                order.push(i);
            }
        }
        order
    }

    fn prioritize_children(
        u: usize,
        blocks: &[JirBlock],
        succs: &[usize],
        block_loop_header: &HashMap<usize, usize>,
        cold_blocks: &HashSet<usize>,
        merging_handlers: &HashSet<usize>,
        early_throw_guards: &HashSet<usize>,
    ) -> Vec<usize> {
        let u_loop = block_loop_header.get(&u).copied();
        let mut list = succs.to_vec();
        list.sort_by_key(|&v| {
            let is_cold = usize::from(cold_blocks.contains(&v));
            let leaves_loop =
                usize::from(u_loop.is_some() && block_loop_header.get(&v).copied() != u_loop);
            let is_non_handler = usize::from(!merging_handlers.contains(&v));
            let is_short_action_return = usize::from(
                early_throw_guards.contains(&v)
                    || (matches!(blocks[v].get_terminator(), JirTerminator::Return(_))
                        && !blocks[v].get_stmts().is_empty()
                        && blocks[v].get_stmts().len() <= 4),
            );
            (
                is_cold,
                1 - leaves_loop,
                is_non_handler,
                is_short_action_return,
            )
        });
        list
    }

    fn build_try_signatures(method: &JirMethod) -> TrySignatures {
        let mut map: TrySignatures = HashMap::new();
        for eh in method.get_exception_handlers() {
            map.entry(eh.get_try_block()).or_default().push((
                eh.get_handler_block(),
                eh.get_catch_type().map(|s| s.to_string()),
            ));
        }
        for v in map.values_mut() {
            // The JVM picks the first matching catch. Reordered handlers
            // are different try signatures, even if their sets are equal.
            let mut seen = HashSet::new();
            v.retain(|entry| seen.insert(entry.clone()));
        }
        map
    }

    fn compute_pred_counts(blocks: &[JirBlock]) -> HashMap<BlockId, usize> {
        let mut counts: HashMap<BlockId, usize> = HashMap::new();
        for blk in blocks {
            for t in blk.get_terminator().targets() {
                *counts.entry(t).or_insert(0) += 1;
            }
        }
        counts
    }

    fn remap_terminator_targets(term: &mut JirTerminator, map: &HashMap<BlockId, BlockId>) -> bool {
        let mut changed = false;
        let remap = |id: &mut BlockId, ch: &mut bool| {
            if let Some(&new_id) = map.get(id)
                && new_id != *id
            {
                *id = new_id;
                *ch = true;
            }
        };
        match term {
            JirTerminator::Goto(t) => remap(t, &mut changed),
            JirTerminator::CondBranch {
                true_target,
                false_target,
                ..
            } => {
                remap(true_target, &mut changed);
                remap(false_target, &mut changed);
            }
            JirTerminator::TableSwitch {
                targets,
                default_target,
                ..
            } => {
                for t in targets.iter_mut() {
                    remap(t, &mut changed);
                }
                remap(default_target, &mut changed);
            }
            JirTerminator::LookupSwitch {
                cases,
                default_target,
                ..
            } => {
                for (_, t) in cases.iter_mut() {
                    remap(t, &mut changed);
                }
                remap(default_target, &mut changed);
            }
            JirTerminator::Return(_)
            | JirTerminator::ThrowNew { .. }
            | JirTerminator::Rethrow(_) => {}
        }
        changed
    }
}
