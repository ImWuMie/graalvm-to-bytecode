use std::collections::{HashMap, HashSet};

use serde::{Deserialize, Serialize};

use crate::field_resolve::FieldSkeleton;
use crate::jir::{BlockId, LocalId};
use crate::liveness::Liveness;
use crate::parallel::ParallelRunner;
use crate::{
    BinaryOp, JavaType, JirBlock, JirClass, JirExpr, JirLocal, JirMethod, JirStmt, JirTerminator,
};

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct StackifyStats {
    copies_propagated: usize,
    exprs_inlined: usize,
    dead_stores_removed: usize,
    locals_before: usize,
    locals_after: usize,
}

impl StackifyStats {
    pub fn merge(&mut self, other: &StackifyStats) {
        self.copies_propagated += other.copies_propagated;
        self.exprs_inlined += other.exprs_inlined;
        self.dead_stores_removed += other.dead_stores_removed;
        self.locals_before += other.locals_before;
        self.locals_after += other.locals_after;
    }

    pub fn get_copies_propagated(&self) -> usize {
        self.copies_propagated
    }

    pub fn get_exprs_inlined(&self) -> usize {
        self.exprs_inlined
    }

    pub fn get_dead_stores_removed(&self) -> usize {
        self.dead_stores_removed
    }

    pub fn get_locals_before(&self) -> usize {
        self.locals_before
    }

    pub fn get_locals_after(&self) -> usize {
        self.locals_after
    }
}

pub struct StackifyPass;

impl StackifyPass {
    pub fn run(classes: &mut [JirClass]) -> StackifyStats {
        Self::run_inner(classes, None)
    }

    pub fn run_with_skeleton(classes: &mut [JirClass], skeleton: &FieldSkeleton) -> StackifyStats {
        Self::run_inner(classes, Some(skeleton))
    }

    fn run_inner(classes: &mut [JirClass], skeleton: Option<&FieldSkeleton>) -> StackifyStats {
        let methods: Vec<&mut JirMethod> = classes
            .iter_mut()
            .flat_map(|cls| cls.get_methods_mut().iter_mut())
            .collect();
        let per_method = ParallelRunner::par_for_each_mut_lpt(
            methods,
            |m| m.get_blocks().len(),
            |m| Self::stackify_method_with_skeleton(m, skeleton),
        );
        let mut total = StackifyStats::default();
        for s in &per_method {
            total.merge(s);
        }
        total
    }

    pub fn stackify_method(method: &mut JirMethod) -> StackifyStats {
        Self::stackify_method_with_skeleton(method, None)
    }

    fn stackify_method_with_skeleton(
        method: &mut JirMethod,
        skeleton: Option<&FieldSkeleton>,
    ) -> StackifyStats {
        let mut stats = StackifyStats::default();
        if method.get_blocks().is_empty() {
            return stats;
        }
        stats.locals_before = method.get_locals().len();

        let local_types: HashMap<LocalId, JavaType> = method
            .get_locals()
            .iter()
            .map(|l| (l.get_id(), l.get_java_type().clone()))
            .collect();

        for _ in 0..6 {
            let mut changed = false;
            changed |=
                Self::propagate_copies_and_consts(method, &local_types, skeleton, &mut stats);
            changed |= Self::coalesce_def_copy_pairs(method, &local_types, skeleton, &mut stats);
            changed |= Self::coalesce_branch_phi_copies(method, &local_types, &mut stats);
            changed |= Self::treeify_single_use_exprs(method, &local_types, &mut stats);
            changed |= Self::eliminate_dead_stores(method, &mut stats);
            if !changed {
                break;
            }
        }

        Self::color_and_compact_locals(method);
        stats.locals_after = method.get_locals().len();
        stats
    }

    fn propagate_copies_and_consts(
        method: &mut JirMethod,
        local_types: &HashMap<LocalId, JavaType>,
        skeleton: Option<&FieldSkeleton>,
        stats: &mut StackifyStats,
    ) -> bool {
        let blocks = method.get_blocks();
        let n = blocks.len();
        if n == 0 {
            return false;
        }
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();

        let mut normal_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (bi, blk) in blocks.iter().enumerate() {
            for t in blk.get_terminator().targets() {
                if let Some(&ti) = id_to_idx.get(&t)
                    && !normal_succs[bi].contains(&ti)
                {
                    normal_succs[bi].push(ti);
                }
            }
        }
        let mut try_to_handlers: Vec<Vec<usize>> = vec![Vec::new(); n];
        for eh in method.get_exception_handlers() {
            if let (Some(&ti), Some(&hi)) = (
                id_to_idx.get(&eh.get_try_block()),
                id_to_idx.get(&eh.get_handler_block()),
            ) && !try_to_handlers[ti].contains(&hi)
            {
                try_to_handlers[ti].push(hi);
            }
        }

        let mut may_write: Vec<HashSet<LocalId>> = vec![HashSet::new(); n];
        for (bi, blk) in blocks.iter().enumerate() {
            for stmt in blk.get_stmts() {
                if let Some(d) = stmt.defined_local() {
                    may_write[bi].insert(d);
                }
            }
        }

        let mut copies_in: Vec<Option<HashMap<LocalId, (LocalId, JavaType)>>> = vec![None; n];
        let mut consts_in: Vec<Option<HashMap<LocalId, JirExpr>>> = vec![None; n];
        let mut dirty = vec![false; n];
        copies_in[0] = Some(HashMap::new());
        consts_in[0] = Some(HashMap::new());
        dirty[0] = true;

        for _ in 0..32 {
            let mut any_dirty = false;
            for bi in 0..n {
                if !dirty[bi] {
                    continue;
                }
                dirty[bi] = false;
                let (Some(mut copies), Some(mut consts)) =
                    (copies_in[bi].clone(), consts_in[bi].clone())
                else {
                    continue;
                };
                if let Some(cid) = blocks[bi].get_exception_catch_local() {
                    Self::invalidate_copies(&mut copies, &mut consts, cid);
                }
                let has_handlers = !try_to_handlers[bi].is_empty();
                let entry_copies = if has_handlers {
                    copies.clone()
                } else {
                    HashMap::new()
                };
                let entry_consts = if has_handlers {
                    consts.clone()
                } else {
                    HashMap::new()
                };

                for stmt in blocks[bi].get_stmts() {
                    Self::step_copy_const_state(
                        stmt,
                        local_types,
                        skeleton,
                        &mut copies,
                        &mut consts,
                    );
                }

                for &si in &normal_succs[bi] {
                    let mut succ_changed = false;
                    if Self::intersect_copy_map(&mut copies_in[si], &copies) {
                        succ_changed = true;
                    }
                    if Self::intersect_const_map(&mut consts_in[si], &consts) {
                        succ_changed = true;
                    }
                    if succ_changed {
                        dirty[si] = true;
                        any_dirty = true;
                    }
                }
                for &hi in &try_to_handlers[bi] {
                    let mut eh_copies = entry_copies.clone();
                    let mut eh_consts = entry_consts.clone();
                    for &w in &may_write[bi] {
                        Self::invalidate_copies(&mut eh_copies, &mut eh_consts, w);
                    }
                    if let Some(cid) = blocks[hi].get_exception_catch_local() {
                        Self::invalidate_copies(&mut eh_copies, &mut eh_consts, cid);
                    }
                    let mut h_changed = false;
                    if Self::intersect_copy_map(&mut copies_in[hi], &eh_copies) {
                        h_changed = true;
                    }
                    if Self::intersect_const_map(&mut consts_in[hi], &eh_consts) {
                        h_changed = true;
                    }
                    if h_changed {
                        dirty[hi] = true;
                        any_dirty = true;
                    }
                }
            }
            if !any_dirty {
                break;
            }
        }

        let mut any_changed = false;
        for (bi, blk) in method.get_blocks_mut().iter_mut().enumerate() {
            let mut copies = copies_in[bi].clone().unwrap_or_default();
            let mut consts = consts_in[bi].clone().unwrap_or_default();
            if let Some(cid) = blk.get_exception_catch_local() {
                Self::invalidate_copies(&mut copies, &mut consts, cid);
            }
            let mut new_stmts = Vec::with_capacity(blk.get_stmts().len());

            for mut stmt in std::mem::take(blk.get_stmts_mut()) {
                if Self::subst_copies_stmt(&mut stmt, &copies, &consts, skeleton) {
                    stats.copies_propagated += 1;
                    any_changed = true;
                }
                if let JirStmt::Assign {
                    dst,
                    expr: JirExpr::Local(src, _),
                } = &stmt
                    && dst == src
                {
                    any_changed = true;
                    continue;
                }
                if let JirStmt::Assign { dst, expr } = &stmt
                    && Self::is_inlineable_const(expr)
                    && consts.get(dst) == Some(expr)
                {
                    stats.dead_stores_removed += 1;
                    any_changed = true;
                    continue;
                }
                Self::step_copy_const_state(&stmt, local_types, skeleton, &mut copies, &mut consts);
                new_stmts.push(stmt);
            }

            let mut term = blk.get_terminator().clone();
            if Self::subst_copies_term(&mut term, &copies, &consts, skeleton) {
                stats.copies_propagated += 1;
                any_changed = true;
            }
            *blk.get_stmts_mut() = new_stmts;
            blk.set_terminator(term);
        }
        any_changed
    }

    fn step_copy_const_state(
        stmt: &JirStmt,
        local_types: &HashMap<LocalId, JavaType>,
        skeleton: Option<&FieldSkeleton>,
        copies: &mut HashMap<LocalId, (LocalId, JavaType)>,
        consts: &mut HashMap<LocalId, JirExpr>,
    ) {
        match stmt {
            JirStmt::Assign {
                dst,
                expr: JirExpr::Local(src, src_ty),
            } => {
                let d = *dst;
                let (root_src, root_ty) = Self::resolve_copy_root(*src, src_ty, copies, skeleton);
                if root_src == d {
                    return;
                }
                Self::invalidate_copies(copies, consts, d);
                if let Some(c) = consts.get(&root_src).cloned()
                    && local_types
                        .get(&d)
                        .is_some_and(|lt| Self::const_compat(&c, lt))
                {
                    consts.insert(d, c);
                }
                if let (Some(d_ty), Some(s_ty)) = (local_types.get(&d), local_types.get(&root_src))
                    && Self::is_copy_subst_compatible(d_ty, s_ty, skeleton)
                    && Self::is_copy_subst_compatible(&root_ty, s_ty, skeleton)
                {
                    copies.insert(d, (root_src, s_ty.clone()));
                }
            }
            JirStmt::Assign { dst, expr } => {
                let d = *dst;
                Self::invalidate_copies(copies, consts, d);
                if Self::is_inlineable_const(expr)
                    && local_types
                        .get(&d)
                        .is_some_and(|lt| Self::const_compat(expr, lt))
                {
                    consts.insert(d, expr.clone());
                }
            }
            JirStmt::Invoke { dst: Some(d), .. }
            | JirStmt::NewInstance { dst: Some(d), .. }
            | JirStmt::StringConcat { dst: d, .. } => {
                Self::invalidate_copies(copies, consts, *d);
            }
            _ => {}
        }
    }

    fn resolve_copy_root(
        mut id: LocalId,
        ty: &JavaType,
        copies: &HashMap<LocalId, (LocalId, JavaType)>,
        skeleton: Option<&FieldSkeleton>,
    ) -> (LocalId, JavaType) {
        let mut cur_ty = ty.clone();
        for _ in 0..8 {
            if let Some((next_id, next_ty)) = copies.get(&id)
                && Self::is_copy_subst_compatible(&cur_ty, next_ty, skeleton)
            {
                id = *next_id;
                cur_ty = next_ty.clone();
                continue;
            }
            break;
        }
        (id, cur_ty)
    }

    fn is_copy_subst_compatible(
        expected_ty: &JavaType,
        replacement_ty: &JavaType,
        skeleton: Option<&FieldSkeleton>,
    ) -> bool {
        if Self::canon_type(expected_ty) == Self::canon_type(replacement_ty) {
            return true;
        }
        if !replacement_ty.is_reference() {
            return false;
        }
        if *expected_ty == JavaType::Object("java/lang/Object".to_string()) {
            return true;
        }
        skeleton.is_some_and(|s| s.is_subtype(replacement_ty, expected_ty))
    }

    fn intersect_copy_map(
        slot: &mut Option<HashMap<LocalId, (LocalId, JavaType)>>,
        incoming: &HashMap<LocalId, (LocalId, JavaType)>,
    ) -> bool {
        match slot {
            None => {
                *slot = Some(incoming.clone());
                true
            }
            Some(existing) => {
                let before = existing.len();
                existing.retain(|k, v| incoming.get(k) == Some(v));
                existing.len() != before
            }
        }
    }

    fn intersect_const_map(
        slot: &mut Option<HashMap<LocalId, JirExpr>>,
        incoming: &HashMap<LocalId, JirExpr>,
    ) -> bool {
        match slot {
            None => {
                *slot = Some(incoming.clone());
                true
            }
            Some(existing) => {
                let before = existing.len();
                existing.retain(|k, v| incoming.get(k) == Some(v));
                existing.len() != before
            }
        }
    }

    fn invalidate_copies(
        copies: &mut HashMap<LocalId, (LocalId, JavaType)>,
        consts: &mut HashMap<LocalId, JirExpr>,
        written: LocalId,
    ) {
        copies.remove(&written);
        copies.retain(|_, (src, _)| *src != written);
        consts.remove(&written);
    }

    fn coalesce_def_copy_pairs(
        method: &mut JirMethod,
        local_types: &HashMap<LocalId, JavaType>,
        skeleton: Option<&FieldSkeleton>,
        stats: &mut StackifyStats,
    ) -> bool {
        let Liveness {
            live_out,
            eh_live_in,
            ..
        } = Liveness::for_stackification(method);
        let mut any_changed = false;
        for (bi, blk) in method.get_blocks_mut().iter_mut().enumerate() {
            if blk.get_stmts().len() < 2 {
                continue;
            }
            let term = blk.get_terminator().clone();
            let stmts = blk.get_stmts_mut();
            let mut i = 0usize;
            while i + 1 < stmts.len() {
                let def_opt = match &stmts[i] {
                    JirStmt::NewInstance { dst: Some(d), .. }
                    | JirStmt::Invoke { dst: Some(d), .. }
                    | JirStmt::StringConcat { dst: d, .. } => Some(*d),
                    _ => None,
                };
                let Some(d) = def_opt else {
                    i += 1;
                    continue;
                };
                let JirStmt::Assign {
                    dst: d2,
                    expr: JirExpr::Local(src, _),
                } = &stmts[i + 1]
                else {
                    i += 1;
                    continue;
                };
                let d2 = *d2;
                if *src != d || d == d2 {
                    i += 1;
                    continue;
                }
                let type_ok = match (local_types.get(&d2), local_types.get(&d)) {
                    (Some(d2_ty), Some(d_ty)) => {
                        Self::is_copy_subst_compatible(d2_ty, d_ty, skeleton)
                    }
                    _ => false,
                };
                if !type_ok || eh_live_in[bi].contains(&d) {
                    i += 1;
                    continue;
                }
                let mut used_later = false;
                let mut redef = false;
                for st in &stmts[i + 2..] {
                    if Self::count_uses_stmt(st, d) > 0 {
                        used_later = true;
                        break;
                    }
                    if st.defined_local() == Some(d) {
                        redef = true;
                        break;
                    }
                }
                if !used_later
                    && !redef
                    && (live_out[bi].contains(&d) || Self::count_uses_term(&term, d) > 0)
                {
                    used_later = true;
                }
                if used_later {
                    i += 1;
                    continue;
                }
                match &mut stmts[i] {
                    JirStmt::NewInstance { dst, .. } | JirStmt::Invoke { dst, .. } => {
                        *dst = Some(d2);
                    }
                    JirStmt::StringConcat { dst, .. } => {
                        *dst = d2;
                    }
                    _ => {}
                }
                stmts.remove(i + 1);
                stats.copies_propagated += 1;
                any_changed = true;
            }
        }
        any_changed
    }

    fn coalesce_branch_phi_copies(
        method: &mut JirMethod,
        local_types: &HashMap<LocalId, JavaType>,
        stats: &mut StackifyStats,
    ) -> bool {
        let Liveness {
            live_in,
            live_out,
            eh_live_in,
        } = Liveness::for_stackification(method);
        let blocks = method.get_blocks();
        let n = blocks.len();
        if n < 3 {
            return false;
        }
        let id_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (bi, blk) in blocks.iter().enumerate() {
            for t in blk.get_terminator().targets() {
                if let Some(&ti) = id_to_idx.get(&t)
                    && !preds[ti].contains(&bi)
                {
                    preds[ti].push(bi);
                }
            }
        }
        let handler_targets: HashSet<BlockId> = method
            .get_exception_handlers()
            .iter()
            .map(|h| h.get_handler_block())
            .collect();

        let mut rewrites: Vec<(usize, Vec<usize>, LocalId, LocalId)> = Vec::new();
        let mut touched_blocks: HashSet<usize> = HashSet::new();

        for (bi, blk) in blocks.iter().enumerate().skip(1) {
            if blk.get_exception_catch_local().is_some()
                || handler_targets.contains(&blk.get_id())
                || preds[bi].len() < 2
                || touched_blocks.contains(&bi)
            {
                continue;
            }
            let Some(JirStmt::Assign {
                dst: dst_id,
                expr: JirExpr::Local(src_id, _),
            }) = blk.get_stmts().first()
            else {
                continue;
            };
            let (dst_id, src_id) = (*dst_id, *src_id);
            if dst_id == src_id {
                continue;
            }
            let same_ty = match (local_types.get(&dst_id), local_types.get(&src_id)) {
                (Some(dt), Some(st)) => Self::canon_type(dt) == Self::canon_type(st),
                _ => false,
            };
            if !same_ty || eh_live_in[bi].contains(&src_id) || eh_live_in[bi].contains(&dst_id) {
                continue;
            }

            let mut src_live_after = false;
            let mut src_redef = false;
            for st in &blk.get_stmts()[1..] {
                if Self::count_uses_stmt(st, src_id) > 0 {
                    src_live_after = true;
                    break;
                }
                if st.defined_local() == Some(src_id) {
                    src_redef = true;
                    break;
                }
            }
            if !src_live_after
                && !src_redef
                && (live_out[bi].contains(&src_id)
                    || Self::count_uses_term(blk.get_terminator(), src_id) > 0)
            {
                src_live_after = true;
            }
            if src_live_after {
                continue;
            }

            let bid = blk.get_id();
            let all_preds_ok = preds[bi].iter().all(|&pi| {
                if pi == bi || touched_blocks.contains(&pi) {
                    return false;
                }
                let pblk = &blocks[pi];
                if *pblk.get_terminator() != JirTerminator::Goto(bid) {
                    return false;
                }
                if live_in[pi].contains(&dst_id)
                    || eh_live_in[pi].contains(&dst_id)
                    || eh_live_in[pi].contains(&src_id)
                {
                    return false;
                }
                let pstmts = pblk.get_stmts();
                let Some(last) = pstmts.last() else {
                    return false;
                };
                if last.defined_local() != Some(src_id) {
                    return false;
                }
                if pstmts.iter().any(|st| {
                    st.defined_local() == Some(dst_id) || Self::count_uses_stmt(st, dst_id) > 0
                }) {
                    return false;
                }
                true
            });
            if !all_preds_ok {
                continue;
            }

            touched_blocks.insert(bi);
            for &pi in &preds[bi] {
                touched_blocks.insert(pi);
            }
            rewrites.push((bi, preds[bi].clone(), src_id, dst_id));
        }

        if rewrites.is_empty() {
            return false;
        }
        let blks = method.get_blocks_mut();
        for (bi, p_list, _src_id, dst_id) in rewrites {
            for pi in p_list {
                if let Some(last) = blks[pi].get_stmts_mut().last_mut() {
                    match last {
                        JirStmt::Assign { dst, .. } | JirStmt::StringConcat { dst, .. } => {
                            *dst = dst_id;
                        }
                        JirStmt::NewInstance { dst, .. } | JirStmt::Invoke { dst, .. } => {
                            *dst = Some(dst_id);
                        }
                        _ => {}
                    }
                }
            }
            blks[bi].get_stmts_mut().remove(0);
            stats.copies_propagated += 1;
        }
        true
    }

    fn treeify_single_use_exprs(
        method: &mut JirMethod,
        local_types: &HashMap<LocalId, JavaType>,
        stats: &mut StackifyStats,
    ) -> bool {
        let Liveness {
            live_out,
            eh_live_in,
            ..
        } = Liveness::for_stackification(method);
        let this_local = if !method.get_signature().is_static() {
            Some(LocalId(0))
        } else {
            None
        };
        let mut any_changed = false;
        for (bi, blk) in method.get_blocks_mut().iter_mut().enumerate() {
            let stmts_len = blk.get_stmts().len();
            if stmts_len == 0 {
                continue;
            }
            let mut out_live = live_out[bi].clone();
            out_live.extend(eh_live_in[bi].iter().copied());

            let mut term = blk.get_terminator().clone();
            let mut stmts = std::mem::take(blk.get_stmts_mut());

            let mut i = stmts.len();
            while i > 0 {
                i -= 1;
                let (dst, candidate_expr, is_invoke) = match &stmts[i] {
                    JirStmt::Assign { dst, expr } => {
                        // Keep the destination of a raw allocation until we
                        // have paired it with its initialization or factory.
                        if matches!(expr, JirExpr::NewObject(_))
                            || Self::contains_select(expr)
                            || Self::expr_depth(expr) > 10
                        {
                            continue;
                        }
                        if local_types.get(dst).map(Self::canon_type)
                            != Some(Self::canon_type(&expr.get_type()))
                        {
                            continue;
                        }
                        (*dst, expr.clone(), Self::expr_has_invoke(expr))
                    }
                    JirStmt::Invoke {
                        dst: Some(dst),
                        kind,
                        owner,
                        name,
                        desc,
                        args,
                        return_type,
                    } => {
                        if name == "<init>"
                            || *return_type == JavaType::Void
                            || desc.ends_with(")V")
                        {
                            continue;
                        }
                        if args
                            .iter()
                            .any(|a| Self::contains_select(a) || Self::expr_depth(a) > 6)
                        {
                            continue;
                        }
                        if local_types.get(dst).map(Self::canon_type)
                            != Some(Self::canon_type(return_type))
                        {
                            continue;
                        }
                        (
                            *dst,
                            JirExpr::Invoke {
                                kind: *kind,
                                owner: owner.clone(),
                                name: name.clone(),
                                desc: desc.clone(),
                                args: args.clone(),
                                return_type: return_type.clone(),
                            },
                            true,
                        )
                    }
                    _ => continue,
                };
                let expr = &candidate_expr;

                let mut total_uses = 0usize;
                let mut use_stmt_idx: Option<usize> = None;
                let mut use_in_term = false;
                let mut redefined_before_end = false;

                for (j, st) in stmts.iter().enumerate().skip(i + 1) {
                    let c = Self::count_uses_stmt(st, dst);
                    if c > 0 {
                        total_uses += c;
                        if use_stmt_idx.is_none() {
                            use_stmt_idx = Some(j);
                        }
                    }
                    if st.defined_local() == Some(dst) {
                        redefined_before_end = true;
                        break;
                    }
                }
                if !redefined_before_end {
                    if out_live.contains(&dst) {
                        continue;
                    }
                    let tc = Self::count_uses_term(&term, dst);
                    if tc > 0 {
                        total_uses += tc;
                        use_in_term = true;
                    }
                } else if eh_live_in[bi].contains(&dst) {
                    continue;
                }

                if total_uses != 1 {
                    continue;
                }

                let consumer_idx = match (use_stmt_idx, use_in_term) {
                    (Some(j), false) => j,
                    (None, true) => stmts.len(),
                    _ => continue,
                };

                let mut deps = HashSet::new();
                expr.collect_uses(&mut deps);
                let expr_reads_mem = Self::expr_reads_memory(expr);
                let expr_can_trap = Self::expr_can_trap_with_this(expr, this_local);

                let mut blocked = false;
                for st in &stmts[i + 1..consumer_idx] {
                    if let Some(d) = st.defined_local() {
                        if deps.contains(&d) {
                            blocked = true;
                            break;
                        }
                        if is_invoke && eh_live_in[bi].contains(&d) {
                            blocked = true;
                            break;
                        }
                    }
                    if is_invoke {
                        if !Self::stmt_is_pure_and_trap_free(st) {
                            blocked = true;
                            break;
                        }
                    } else {
                        if expr_reads_mem && Self::stmt_writes_memory(st) {
                            blocked = true;
                            break;
                        }
                        if expr_can_trap && !Self::stmt_is_pure_and_trap_free(st) {
                            blocked = true;
                            break;
                        }
                    }
                }
                if blocked {
                    continue;
                }

                if is_invoke {
                    let order_ok = if consumer_idx < stmts.len() {
                        Self::is_safe_invoke_inline_stmt(&stmts[consumer_idx], dst)
                    } else {
                        Self::is_safe_invoke_inline_term(&term, dst)
                    };
                    if !order_ok {
                        continue;
                    }
                } else if expr_can_trap {
                    let order_ok = if consumer_idx < stmts.len() {
                        Self::is_safe_trap_inline_stmt(&stmts[consumer_idx], dst)
                    } else {
                        Self::is_safe_trap_inline_term(&term, dst)
                    };
                    if !order_ok {
                        continue;
                    }
                }

                let replaced = if consumer_idx < stmts.len() {
                    Self::replace_single_use_stmt(&mut stmts[consumer_idx], dst, &candidate_expr)
                } else {
                    Self::replace_single_use_term(&mut term, dst, &candidate_expr)
                };
                if replaced {
                    stmts.remove(i);
                    stats.exprs_inlined += 1;
                    any_changed = true;
                }
            }

            *blk.get_stmts_mut() = stmts;
            blk.set_terminator(term);
        }
        any_changed
    }

    fn eliminate_dead_stores(method: &mut JirMethod, stats: &mut StackifyStats) -> bool {
        let Liveness {
            live_out,
            eh_live_in,
            ..
        } = Liveness::for_stackification(method);
        let mut any_changed = false;
        for (bi, blk) in method.get_blocks_mut().iter_mut().enumerate() {
            let mut live = live_out[bi].clone();
            blk.get_terminator().collect_uses(&mut live);

            let old = std::mem::take(blk.get_stmts_mut());
            let mut kept_rev = Vec::with_capacity(old.len());

            for mut stmt in old.into_iter().rev() {
                if !eh_live_in[bi].is_empty() && !Self::stmt_is_pure_and_trap_free(&stmt) {
                    live.extend(eh_live_in[bi].iter().copied());
                }
                match &mut stmt {
                    JirStmt::Assign { dst, expr } => {
                        if !live.contains(dst) && Self::is_droppable_expr(expr) {
                            stats.dead_stores_removed += 1;
                            any_changed = true;
                            continue;
                        }
                        live.remove(dst);
                        expr.collect_uses(&mut live);
                    }
                    JirStmt::Invoke { dst, args, .. } | JirStmt::NewInstance { dst, args, .. } => {
                        if let Some(d) = *dst {
                            if !live.contains(&d) {
                                *dst = None;
                                stats.dead_stores_removed += 1;
                                any_changed = true;
                            } else {
                                live.remove(&d);
                            }
                        }
                        for a in args {
                            a.collect_uses(&mut live);
                        }
                    }
                    JirStmt::StringConcat { dst, args, .. } => {
                        live.remove(dst);
                        for a in args {
                            a.collect_uses(&mut live);
                        }
                    }
                    JirStmt::StoreStatic { value, .. } => {
                        value.collect_uses(&mut live);
                    }
                    JirStmt::StoreField { object, value, .. } => {
                        object.collect_uses(&mut live);
                        value.collect_uses(&mut live);
                    }
                    JirStmt::StoreArray {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        array.collect_uses(&mut live);
                        index.collect_uses(&mut live);
                        value.collect_uses(&mut live);
                    }
                    JirStmt::DiagnosticStub { .. } => {}
                }
                kept_rev.push(stmt);
            }
            kept_rev.reverse();
            *blk.get_stmts_mut() = kept_rev;
        }
        any_changed
    }

    fn color_and_compact_locals(method: &mut JirMethod) {
        let mut referenced: HashSet<LocalId> = HashSet::new();
        for loc in method.get_locals() {
            if loc.is_param() {
                referenced.insert(loc.get_id());
            }
        }
        for blk in method.get_blocks() {
            if let Some(cid) = blk.get_exception_catch_local() {
                referenced.insert(cid);
            }
            for stmt in blk.get_stmts() {
                if let Some(d) = stmt.defined_local() {
                    referenced.insert(d);
                }
                stmt.collect_uses(&mut referenced);
            }
            blk.get_terminator().collect_uses(&mut referenced);
        }

        let param_ids: HashSet<LocalId> = method
            .get_locals()
            .iter()
            .filter(|l| l.is_param())
            .map(|l| l.get_id())
            .collect();

        let Liveness {
            live_in,
            live_out,
            eh_live_in,
        } = Liveness::for_stackification(method);

        let mut adj: HashMap<LocalId, HashSet<LocalId>> = HashMap::new();
        let add_edge = |g: &mut HashMap<LocalId, HashSet<LocalId>>, a: LocalId, b: LocalId| {
            if a != b {
                g.entry(a).or_default().insert(b);
                g.entry(b).or_default().insert(a);
            }
        };

        for (bi, blk) in method.get_blocks().iter().enumerate() {
            let mut live = live_out[bi].clone();
            blk.get_terminator().collect_uses(&mut live);

            for stmt in blk.get_stmts().iter().rev() {
                if !eh_live_in[bi].is_empty() && !Self::stmt_is_pure_and_trap_free(stmt) {
                    live.extend(eh_live_in[bi].iter().copied());
                }
                if let Some(d) = stmt.defined_local() {
                    for &v in &live {
                        add_edge(&mut adj, d, v);
                    }
                    live.remove(&d);
                }
                stmt.collect_uses(&mut live);
            }

            if let Some(cid) = blk.get_exception_catch_local() {
                for &v in &live {
                    add_edge(&mut adj, cid, v);
                }
                for &v in &live_in[bi] {
                    add_edge(&mut adj, cid, v);
                }
            }

            let in_vec: Vec<LocalId> = live_in[bi].iter().copied().collect();
            for i in 0..in_vec.len() {
                for j in i + 1..in_vec.len() {
                    add_edge(&mut adj, in_vec[i], in_vec[j]);
                }
            }
        }

        let mut by_type: HashMap<JavaType, Vec<LocalId>> = HashMap::new();
        let mut type_order: Vec<JavaType> = Vec::new();
        for loc in method.get_locals() {
            let id = loc.get_id();
            if param_ids.contains(&id) || !referenced.contains(&id) {
                continue;
            }
            let ty = loc.get_java_type().clone();
            if !by_type.contains_key(&ty) {
                type_order.push(ty.clone());
            }
            by_type.entry(ty).or_default().push(id);
        }

        let mut new_locals: Vec<JirLocal> = Vec::new();
        let mut remap: HashMap<LocalId, LocalId> = HashMap::new();

        let mut params: Vec<&JirLocal> = method
            .get_locals()
            .iter()
            .filter(|l| l.is_param())
            .collect();
        params.sort_by_key(|l| l.get_id().0);
        for p in params {
            let nid = LocalId(new_locals.len() as u32);
            remap.insert(p.get_id(), nid);
            new_locals.push(JirLocal::new(
                nid,
                p.get_name().to_string(),
                p.get_java_type().clone(),
                true,
            ));
        }

        for ty in type_order {
            let Some(mut members) = by_type.remove(&ty) else {
                continue;
            };
            members.sort_by(|a, b| {
                let da = adj.get(a).map_or(0, |s| s.len());
                let db = adj.get(b).map_or(0, |s| s.len());
                db.cmp(&da).then_with(|| a.0.cmp(&b.0))
            });

            let mut color_groups: Vec<(LocalId, Vec<LocalId>)> = Vec::new();
            for m in members {
                let neighbors = adj.get(&m);
                let mut assigned = None;
                for (cid, group) in &mut color_groups {
                    let conflicts =
                        neighbors.is_some_and(|ns| group.iter().any(|g| ns.contains(g)));
                    if !conflicts {
                        group.push(m);
                        assigned = Some(*cid);
                        break;
                    }
                }
                let target_id = match assigned {
                    Some(cid) => cid,
                    None => {
                        let nid = LocalId(new_locals.len() as u32);
                        new_locals.push(JirLocal::new(
                            nid,
                            format!("v_{}", nid.0),
                            ty.clone(),
                            false,
                        ));
                        color_groups.push((nid, vec![m]));
                        nid
                    }
                };
                remap.insert(m, target_id);
            }
        }

        *method.get_locals_mut() = new_locals;
        for blk in method.get_blocks_mut() {
            if let Some(cid) = blk.get_exception_catch_local()
                && let Some(&nc) = remap.get(&cid)
            {
                let old_stmts = std::mem::take(blk.get_stmts_mut());
                let old_term = blk.get_terminator().clone();
                *blk = JirBlock::new(blk.get_id(), blk.get_source_va(), old_stmts, old_term)
                    .with_exception_catch(Some(nc));
            }
            for stmt in blk.get_stmts_mut() {
                Self::remap_local_ids_stmt(stmt, &remap);
            }
            let mut term = blk.get_terminator().clone();
            Self::remap_local_ids_term(&mut term, &remap);
            blk.set_terminator(term);
        }
    }

    fn subst_copies_expr(
        expr: &mut JirExpr,
        copies: &HashMap<LocalId, (LocalId, JavaType)>,
        consts: &HashMap<LocalId, JirExpr>,
        skeleton: Option<&FieldSkeleton>,
    ) -> bool {
        match expr {
            JirExpr::Local(id, ty) => {
                if let Some(c) = consts.get(id)
                    && Self::const_compat(c, ty)
                {
                    *expr = c.clone();
                    return true;
                }
                if let Some((src, src_ty)) = copies.get(id)
                    && Self::is_copy_subst_compatible(ty, src_ty, skeleton)
                {
                    *id = *src;
                    *ty = src_ty.clone();
                    return true;
                }
                false
            }
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::subst_copies_expr(object, copies, consts, skeleton),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                let c1 = Self::subst_copies_expr(array, copies, consts, skeleton);
                let c2 = Self::subst_copies_expr(index, copies, consts, skeleton);
                c1 || c2
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                let c1 = Self::subst_copies_expr(lhs, copies, consts, skeleton);
                let c2 = Self::subst_copies_expr(rhs, copies, consts, skeleton);
                c1 || c2
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                let c1 = Self::subst_copies_expr(lhs, copies, consts, skeleton);
                let c2 = Self::subst_copies_expr(rhs, copies, consts, skeleton);
                let c3 = Self::subst_copies_expr(true_val, copies, consts, skeleton);
                let c4 = Self::subst_copies_expr(false_val, copies, consts, skeleton);
                c1 || c2 || c3 || c4
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                let mut ch = false;
                for a in captured_args {
                    ch |= Self::subst_copies_expr(a, copies, consts, skeleton);
                }
                ch
            }
            _ => false,
        }
    }

    fn subst_copies_stmt(
        stmt: &mut JirStmt,
        copies: &HashMap<LocalId, (LocalId, JavaType)>,
        consts: &HashMap<LocalId, JirExpr>,
        skeleton: Option<&FieldSkeleton>,
    ) -> bool {
        match stmt {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                Self::subst_copies_expr(expr, copies, consts, skeleton)
            }
            JirStmt::StoreField { object, value, .. } => {
                let c1 = Self::subst_copies_expr(object, copies, consts, skeleton);
                let c2 = Self::subst_copies_expr(value, copies, consts, skeleton);
                c1 || c2
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                let c1 = Self::subst_copies_expr(array, copies, consts, skeleton);
                let c2 = Self::subst_copies_expr(index, copies, consts, skeleton);
                let c3 = Self::subst_copies_expr(value, copies, consts, skeleton);
                c1 || c2 || c3
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                let mut ch = false;
                for a in args {
                    ch |= Self::subst_copies_expr(a, copies, consts, skeleton);
                }
                ch
            }
            JirStmt::DiagnosticStub { .. } => false,
        }
    }

    fn subst_copies_term(
        term: &mut JirTerminator,
        copies: &HashMap<LocalId, (LocalId, JavaType)>,
        consts: &HashMap<LocalId, JirExpr>,
        skeleton: Option<&FieldSkeleton>,
    ) -> bool {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                let c1 = Self::subst_copies_expr(lhs, copies, consts, skeleton);
                let c2 = Self::subst_copies_expr(rhs, copies, consts, skeleton);
                c1 || c2
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::subst_copies_expr(e, copies, consts, skeleton)
            }
            JirTerminator::TableSwitch { index, .. } => {
                Self::subst_copies_expr(index, copies, consts, skeleton)
            }
            JirTerminator::LookupSwitch { key, .. } => {
                Self::subst_copies_expr(key, copies, consts, skeleton)
            }
            _ => false,
        }
    }

    fn is_safe_trap_inline_stmt(stmt: &JirStmt, target: LocalId) -> bool {
        match stmt {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                Self::is_safe_trap_inline_expr(expr, target)
            }
            JirStmt::StoreField { object, value, .. } => {
                if Self::count_uses_expr(object, target) > 0 {
                    Self::is_safe_trap_inline_expr(object, target)
                } else {
                    !Self::expr_can_trap(object) && Self::is_safe_trap_inline_expr(value, target)
                }
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                if Self::count_uses_expr(array, target) > 0 {
                    Self::is_safe_trap_inline_expr(array, target)
                } else if Self::count_uses_expr(index, target) > 0 {
                    !Self::expr_can_trap(array) && Self::is_safe_trap_inline_expr(index, target)
                } else {
                    !Self::expr_can_trap(array)
                        && !Self::expr_can_trap(index)
                        && Self::is_safe_trap_inline_expr(value, target)
                }
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                for a in args {
                    if Self::count_uses_expr(a, target) > 0 {
                        return Self::is_safe_trap_inline_expr(a, target);
                    }
                    if Self::expr_can_trap(a) {
                        return false;
                    }
                }
                false
            }
            JirStmt::DiagnosticStub { .. } => false,
        }
    }

    fn is_safe_trap_inline_term(term: &JirTerminator, target: LocalId) -> bool {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                if Self::count_uses_expr(lhs, target) > 0 {
                    Self::is_safe_trap_inline_expr(lhs, target)
                } else {
                    !Self::expr_can_trap(lhs) && Self::is_safe_trap_inline_expr(rhs, target)
                }
            }
            JirTerminator::Return(Some(e))
            | JirTerminator::Rethrow(e)
            | JirTerminator::TableSwitch { index: e, .. }
            | JirTerminator::LookupSwitch { key: e, .. } => {
                Self::is_safe_trap_inline_expr(e, target)
            }
            _ => false,
        }
    }

    fn is_safe_trap_inline_expr(expr: &JirExpr, target: LocalId) -> bool {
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
            } => Self::is_safe_trap_inline_expr(object, target),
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
                if Self::count_uses_expr(array, target) > 0 {
                    Self::is_safe_trap_inline_expr(array, target)
                } else {
                    !Self::expr_can_trap(array) && Self::is_safe_trap_inline_expr(index, target)
                }
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                if Self::count_uses_expr(true_val, target) > 0
                    || Self::count_uses_expr(false_val, target) > 0
                {
                    false
                } else if Self::count_uses_expr(lhs, target) > 0 {
                    Self::is_safe_trap_inline_expr(lhs, target)
                } else {
                    !Self::expr_can_trap(lhs) && Self::is_safe_trap_inline_expr(rhs, target)
                }
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    if Self::count_uses_expr(a, target) > 0 {
                        return Self::is_safe_trap_inline_expr(a, target);
                    }
                    if Self::expr_can_trap(a) {
                        return false;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn is_safe_invoke_inline_stmt(stmt: &JirStmt, target: LocalId) -> bool {
        match stmt {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                Self::is_safe_invoke_inline_expr(expr, target)
            }
            JirStmt::StoreField { object, value, .. } => {
                if Self::count_uses_expr(object, target) > 0 {
                    Self::is_safe_invoke_inline_expr(object, target)
                } else {
                    Self::is_droppable_expr(object)
                        && Self::is_safe_invoke_inline_expr(value, target)
                }
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                if Self::count_uses_expr(array, target) > 0 {
                    Self::is_safe_invoke_inline_expr(array, target)
                } else if Self::count_uses_expr(index, target) > 0 {
                    Self::is_droppable_expr(array)
                        && Self::is_safe_invoke_inline_expr(index, target)
                } else {
                    Self::is_droppable_expr(array)
                        && Self::is_droppable_expr(index)
                        && Self::is_safe_invoke_inline_expr(value, target)
                }
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                for a in args {
                    if Self::count_uses_expr(a, target) > 0 {
                        return Self::is_safe_invoke_inline_expr(a, target);
                    }
                    if !Self::is_droppable_expr(a) {
                        return false;
                    }
                }
                false
            }
            JirStmt::DiagnosticStub { .. } => false,
        }
    }

    fn is_safe_invoke_inline_term(term: &JirTerminator, target: LocalId) -> bool {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                if Self::count_uses_expr(lhs, target) > 0 {
                    Self::is_safe_invoke_inline_expr(lhs, target)
                } else {
                    Self::is_droppable_expr(lhs) && Self::is_safe_invoke_inline_expr(rhs, target)
                }
            }
            JirTerminator::Return(Some(e))
            | JirTerminator::Rethrow(e)
            | JirTerminator::TableSwitch { index: e, .. }
            | JirTerminator::LookupSwitch { key: e, .. } => {
                Self::is_safe_invoke_inline_expr(e, target)
            }
            _ => false,
        }
    }

    fn is_safe_invoke_inline_expr(expr: &JirExpr, target: LocalId) -> bool {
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
            } => Self::is_safe_invoke_inline_expr(object, target),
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
                if Self::count_uses_expr(array, target) > 0 {
                    Self::is_safe_invoke_inline_expr(array, target)
                } else {
                    Self::is_droppable_expr(array)
                        && Self::is_safe_invoke_inline_expr(index, target)
                }
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    if Self::count_uses_expr(a, target) > 0 {
                        return Self::is_safe_invoke_inline_expr(a, target);
                    }
                    if !Self::is_droppable_expr(a) {
                        return false;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn replace_single_use_expr(expr: &mut JirExpr, target: LocalId, rep: &JirExpr) -> bool {
        match expr {
            JirExpr::Local(id, _) if *id == target => {
                *expr = rep.clone();
                true
            }
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::replace_single_use_expr(object, target, rep),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                Self::replace_single_use_expr(array, target, rep)
                    || Self::replace_single_use_expr(index, target, rep)
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::replace_single_use_expr(lhs, target, rep)
                    || Self::replace_single_use_expr(rhs, target, rep)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::replace_single_use_expr(lhs, target, rep)
                    || Self::replace_single_use_expr(rhs, target, rep)
                    || Self::replace_single_use_expr(true_val, target, rep)
                    || Self::replace_single_use_expr(false_val, target, rep)
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    if Self::replace_single_use_expr(a, target, rep) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn replace_single_use_stmt(stmt: &mut JirStmt, target: LocalId, rep: &JirExpr) -> bool {
        match stmt {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                Self::replace_single_use_expr(expr, target, rep)
            }
            JirStmt::StoreField { object, value, .. } => {
                Self::replace_single_use_expr(object, target, rep)
                    || Self::replace_single_use_expr(value, target, rep)
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::replace_single_use_expr(array, target, rep)
                    || Self::replace_single_use_expr(index, target, rep)
                    || Self::replace_single_use_expr(value, target, rep)
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                for a in args {
                    if Self::replace_single_use_expr(a, target, rep) {
                        return true;
                    }
                }
                false
            }
            JirStmt::DiagnosticStub { .. } => false,
        }
    }

    fn replace_single_use_term(term: &mut JirTerminator, target: LocalId, rep: &JirExpr) -> bool {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::replace_single_use_expr(lhs, target, rep)
                    || Self::replace_single_use_expr(rhs, target, rep)
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::replace_single_use_expr(e, target, rep)
            }
            JirTerminator::TableSwitch { index, .. } => {
                Self::replace_single_use_expr(index, target, rep)
            }
            JirTerminator::LookupSwitch { key, .. } => {
                Self::replace_single_use_expr(key, target, rep)
            }
            _ => false,
        }
    }

    fn count_uses_expr(expr: &JirExpr, target: LocalId) -> usize {
        match expr {
            JirExpr::Local(id, _) => usize::from(*id == target),
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::count_uses_expr(object, target),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => Self::count_uses_expr(array, target) + Self::count_uses_expr(index, target),
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::count_uses_expr(lhs, target) + Self::count_uses_expr(rhs, target)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::count_uses_expr(lhs, target)
                    + Self::count_uses_expr(rhs, target)
                    + Self::count_uses_expr(true_val, target)
                    + Self::count_uses_expr(false_val, target)
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => captured_args
                .iter()
                .map(|a| Self::count_uses_expr(a, target))
                .sum(),
            _ => 0,
        }
    }

    fn count_uses_stmt(stmt: &JirStmt, target: LocalId) -> usize {
        match stmt {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                Self::count_uses_expr(expr, target)
            }
            JirStmt::StoreField { object, value, .. } => {
                Self::count_uses_expr(object, target) + Self::count_uses_expr(value, target)
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::count_uses_expr(array, target)
                    + Self::count_uses_expr(index, target)
                    + Self::count_uses_expr(value, target)
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                args.iter().map(|a| Self::count_uses_expr(a, target)).sum()
            }
            JirStmt::DiagnosticStub { .. } => 0,
        }
    }

    fn count_uses_term(term: &JirTerminator, target: LocalId) -> usize {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::count_uses_expr(lhs, target) + Self::count_uses_expr(rhs, target)
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::count_uses_expr(e, target)
            }
            JirTerminator::TableSwitch { index, .. } => Self::count_uses_expr(index, target),
            JirTerminator::LookupSwitch { key, .. } => Self::count_uses_expr(key, target),
            _ => 0,
        }
    }

    fn remap_local_ids_expr(expr: &mut JirExpr, remap: &HashMap<LocalId, LocalId>) {
        match expr {
            JirExpr::Local(id, _) => {
                if let Some(&nid) = remap.get(id) {
                    *id = nid;
                }
            }
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::remap_local_ids_expr(object, remap),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                Self::remap_local_ids_expr(array, remap);
                Self::remap_local_ids_expr(index, remap);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::remap_local_ids_expr(lhs, remap);
                Self::remap_local_ids_expr(rhs, remap);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::remap_local_ids_expr(lhs, remap);
                Self::remap_local_ids_expr(rhs, remap);
                Self::remap_local_ids_expr(true_val, remap);
                Self::remap_local_ids_expr(false_val, remap);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    Self::remap_local_ids_expr(a, remap);
                }
            }
            _ => {}
        }
    }

    fn remap_local_ids_stmt(stmt: &mut JirStmt, remap: &HashMap<LocalId, LocalId>) {
        match stmt {
            JirStmt::Assign { dst, expr } => {
                if let Some(&nid) = remap.get(dst) {
                    *dst = nid;
                }
                Self::remap_local_ids_expr(expr, remap);
            }
            JirStmt::StoreStatic { value, .. } => {
                Self::remap_local_ids_expr(value, remap);
            }
            JirStmt::StoreField { object, value, .. } => {
                Self::remap_local_ids_expr(object, remap);
                Self::remap_local_ids_expr(value, remap);
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::remap_local_ids_expr(array, remap);
                Self::remap_local_ids_expr(index, remap);
                Self::remap_local_ids_expr(value, remap);
            }
            JirStmt::Invoke { dst, args, .. } | JirStmt::NewInstance { dst, args, .. } => {
                if let Some(d) = dst
                    && let Some(&nid) = remap.get(d)
                {
                    *d = nid;
                }
                for a in args {
                    Self::remap_local_ids_expr(a, remap);
                }
            }
            JirStmt::StringConcat { dst, args, .. } => {
                if let Some(&nid) = remap.get(dst) {
                    *dst = nid;
                }
                for a in args {
                    Self::remap_local_ids_expr(a, remap);
                }
            }
            JirStmt::DiagnosticStub { .. } => {}
        }
    }

    fn remap_local_ids_term(term: &mut JirTerminator, remap: &HashMap<LocalId, LocalId>) {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::remap_local_ids_expr(lhs, remap);
                Self::remap_local_ids_expr(rhs, remap);
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::remap_local_ids_expr(e, remap);
            }
            JirTerminator::TableSwitch { index, .. } => {
                Self::remap_local_ids_expr(index, remap);
            }
            JirTerminator::LookupSwitch { key, .. } => {
                Self::remap_local_ids_expr(key, remap);
            }
            _ => {}
        }
    }

    fn contains_select(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::Select { .. } => true,
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::contains_select(object),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            }
            | JirExpr::Binary {
                lhs: array,
                rhs: index,
                ..
            } => Self::contains_select(array) || Self::contains_select(index),
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => captured_args.iter().any(Self::contains_select),
            _ => false,
        }
    }

    fn expr_depth(expr: &JirExpr) -> usize {
        match expr {
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => 1 + Self::expr_depth(object),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            }
            | JirExpr::Binary {
                lhs: array,
                rhs: index,
                ..
            } => 1 + Self::expr_depth(array).max(Self::expr_depth(index)),
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                1 + captured_args
                    .iter()
                    .map(Self::expr_depth)
                    .max()
                    .unwrap_or(0)
            }
            _ => 1,
        }
    }

    fn expr_reads_memory(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::LoadStatic { .. }
            | JirExpr::LoadField { .. }
            | JirExpr::LoadArray { .. }
            | JirExpr::ArrayLength(_)
            | JirExpr::LoadUtf16CharLE { .. }
            | JirExpr::StringUtf16Bytes(_)
            | JirExpr::NewObject(_)
            | JirExpr::NewArray { .. }
            | JirExpr::Invoke { .. } => true,
            JirExpr::Unary { operand, .. }
            | JirExpr::InstanceOf { expr: operand, .. }
            | JirExpr::CheckCast { expr: operand, .. } => Self::expr_reads_memory(operand),
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::expr_reads_memory(lhs) || Self::expr_reads_memory(rhs)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::expr_reads_memory(lhs)
                    || Self::expr_reads_memory(rhs)
                    || Self::expr_reads_memory(true_val)
                    || Self::expr_reads_memory(false_val)
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                captured_args.iter().any(Self::expr_reads_memory)
            }
            _ => false,
        }
    }

    fn expr_can_trap_with_this(expr: &JirExpr, this_local: Option<LocalId>) -> bool {
        match expr {
            JirExpr::LoadField { object, .. } => {
                !matches!(object.as_ref(), JirExpr::Local(id, _) if Some(*id) == this_local)
            }
            JirExpr::LoadStatic { .. }
            | JirExpr::LoadArray { .. }
            | JirExpr::ArrayLength(_)
            | JirExpr::LoadUtf16CharLE { .. }
            | JirExpr::StringUtf16Bytes(_)
            | JirExpr::NewObject(_)
            | JirExpr::NewArray { .. }
            | JirExpr::CheckCast { .. }
            | JirExpr::Invoke { .. } => true,
            JirExpr::Binary { op, lhs, rhs, .. } => {
                matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    || Self::expr_can_trap_with_this(lhs, this_local)
                    || Self::expr_can_trap_with_this(rhs, this_local)
            }
            JirExpr::Unary { operand, .. } | JirExpr::InstanceOf { expr: operand, .. } => {
                Self::expr_can_trap_with_this(operand, this_local)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::expr_can_trap_with_this(lhs, this_local)
                    || Self::expr_can_trap_with_this(rhs, this_local)
                    || Self::expr_can_trap_with_this(true_val, this_local)
                    || Self::expr_can_trap_with_this(false_val, this_local)
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => captured_args
                .iter()
                .any(|a| Self::expr_can_trap_with_this(a, this_local)),
            _ => false,
        }
    }

    fn expr_can_trap(expr: &JirExpr) -> bool {
        Self::expr_can_trap_with_this(expr, None)
    }

    pub(crate) fn is_droppable_expr(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::Local(_, _)
            | JirExpr::ConstInt(_)
            | JirExpr::ConstLong(_)
            | JirExpr::ConstFloat(_)
            | JirExpr::ConstDouble(_)
            | JirExpr::ConstNull
            | JirExpr::ConstString(_)
            | JirExpr::ConstClass(_) => true,
            JirExpr::Unary { operand, .. } | JirExpr::InstanceOf { expr: operand, .. } => {
                Self::is_droppable_expr(operand)
            }
            JirExpr::Binary { op, lhs, rhs, .. } => {
                !matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    && Self::is_droppable_expr(lhs)
                    && Self::is_droppable_expr(rhs)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::is_droppable_expr(lhs)
                    && Self::is_droppable_expr(rhs)
                    && Self::is_droppable_expr(true_val)
                    && Self::is_droppable_expr(false_val)
            }
            _ => false,
        }
    }

    fn expr_has_invoke(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::Invoke { .. } => true,
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::expr_has_invoke(object),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            }
            | JirExpr::Binary {
                lhs: array,
                rhs: index,
                ..
            } => Self::expr_has_invoke(array) || Self::expr_has_invoke(index),
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::expr_has_invoke(lhs)
                    || Self::expr_has_invoke(rhs)
                    || Self::expr_has_invoke(true_val)
                    || Self::expr_has_invoke(false_val)
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                captured_args.iter().any(Self::expr_has_invoke)
            }
            _ => false,
        }
    }

    fn stmt_writes_memory(stmt: &JirStmt) -> bool {
        match stmt {
            JirStmt::StoreStatic { .. }
            | JirStmt::StoreField { .. }
            | JirStmt::StoreArray { .. }
            | JirStmt::Invoke { .. }
            | JirStmt::NewInstance { .. }
            | JirStmt::StringConcat { .. }
            | JirStmt::DiagnosticStub { .. } => true,
            JirStmt::Assign { expr, .. } => Self::expr_has_invoke(expr),
        }
    }

    fn stmt_is_pure_and_trap_free(stmt: &JirStmt) -> bool {
        match stmt {
            JirStmt::Assign { expr, .. } => Self::is_droppable_expr(expr),
            _ => false,
        }
    }

    fn is_inlineable_const(expr: &JirExpr) -> bool {
        matches!(
            expr,
            JirExpr::ConstInt(_)
                | JirExpr::ConstLong(_)
                | JirExpr::ConstFloat(_)
                | JirExpr::ConstDouble(_)
                | JirExpr::ConstNull
                | JirExpr::ConstString(_)
                | JirExpr::ConstClass(_)
        )
    }

    fn const_compat(c: &JirExpr, expected: &JavaType) -> bool {
        match c {
            JirExpr::ConstInt(_) => expected.is_int_like(),
            JirExpr::ConstLong(_) => *expected == JavaType::Long,
            JirExpr::ConstFloat(_) => *expected == JavaType::Float,
            JirExpr::ConstDouble(_) => *expected == JavaType::Double,
            JirExpr::ConstNull => expected.is_reference(),
            JirExpr::ConstString(_) => {
                *expected == JavaType::Object("java/lang/String".to_string())
                    || *expected == JavaType::Object("java/lang/Object".to_string())
            }
            JirExpr::ConstClass(_) => {
                *expected == JavaType::Object("java/lang/Class".to_string())
                    || *expected == JavaType::Object("java/lang/Object".to_string())
            }
            _ => false,
        }
    }

    fn canon_type(ty: &JavaType) -> JavaType {
        if ty.is_int_like() {
            JavaType::Int
        } else {
            ty.clone()
        }
    }
}
