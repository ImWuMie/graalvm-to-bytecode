use std::collections::{BTreeSet, HashMap, HashSet};

use crate::jir::{BlockId, LocalId};
use crate::liveness::Liveness;
use crate::{
    InvokeKind, JavaType, JirBlock, JirExceptionHandler, JirExpr, JirLocal, JirMethod, JirStmt,
    JirTerminator, MethodSignature,
};

pub struct MethodOutliner;

impl MethodOutliner {
    pub fn split_once(
        owner_internal: &str,
        is_interface: bool,
        method: &JirMethod,
        helper_counter: &mut usize,
    ) -> Option<(JirMethod, JirMethod)> {
        if method.get_blocks().is_empty() {
            return None;
        }
        if let Some(res) =
            Self::try_outline_subgraph(owner_internal, is_interface, method, helper_counter)
        {
            return Some(res);
        }
        Self::try_outline_giant_block(owner_internal, is_interface, method, helper_counter)
    }

    fn try_outline_subgraph(
        owner_internal: &str,
        is_interface: bool,
        method: &JirMethod,
        helper_counter: &mut usize,
    ) -> Option<(JirMethod, JirMethod)> {
        let blocks = method.get_blocks();
        let n = blocks.len();
        if n < 3 {
            return None;
        }

        let bid_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let local_types: HashMap<LocalId, JavaType> = method
            .get_locals()
            .iter()
            .map(|l| (l.get_id(), l.get_java_type().clone()))
            .collect();

        let mut normal_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut all_succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut all_preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut eh_targets_of: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut is_eh_handler: Vec<bool> = vec![false; n];

        for (i, blk) in blocks.iter().enumerate() {
            for t in blk.get_terminator().targets() {
                if let Some(&ti) = bid_to_idx.get(&t) {
                    if !normal_succs[i].contains(&ti) {
                        normal_succs[i].push(ti);
                    }
                    if !all_succs[i].contains(&ti) {
                        all_succs[i].push(ti);
                        all_preds[ti].push(i);
                    }
                }
            }
        }
        for h in method.get_exception_handlers() {
            if let (Some(&ti), Some(&hi)) = (
                bid_to_idx.get(&h.get_try_block()),
                bid_to_idx.get(&h.get_handler_block()),
            ) {
                is_eh_handler[hi] = true;
                if !eh_targets_of[ti].contains(&hi) {
                    eh_targets_of[ti].push(hi);
                }
                if !all_succs[ti].contains(&hi) {
                    all_succs[ti].push(hi);
                    all_preds[hi].push(ti);
                }
            }
        }

        let doms = Self::compute_dominators(n, &all_preds);
        let live_in = Liveness::for_outlining(method, &bid_to_idx).live_in;
        let total_stmts: usize = blocks.iter().map(|b| b.get_stmts().len().max(1)).sum();
        let target_stmts = total_stmts / 2;

        struct Candidate {
            entry: usize,
            region: BTreeSet<usize>,
            exit_target: Option<usize>,
            ret_local: Option<LocalId>,
            live_in_locals: Vec<LocalId>,
            score: usize,
        }

        let mut best: Option<Candidate> = None;

        for entry in 1..n {
            if is_eh_handler[entry] || !doms[entry].contains(&0) {
                continue;
            }
            let mut region: BTreeSet<usize> = BTreeSet::new();
            for (b, d) in doms.iter().enumerate() {
                if d.contains(&entry) {
                    region.insert(b);
                }
            }
            if region.len() < 2 || region.len() >= n {
                continue;
            }
            let region_stmts: usize = region
                .iter()
                .map(|&b| blocks[b].get_stmts().len().max(1))
                .sum();
            if region_stmts * 10 < total_stmts || region_stmts >= total_stmts {
                continue;
            }

            let mut boundary_ok = true;
            let mut has_return = false;
            let mut normal_exits: BTreeSet<usize> = BTreeSet::new();
            for &b in &region {
                if Self::block_has_unsafe_special(&blocks[b]) {
                    boundary_ok = false;
                    break;
                }
                if matches!(blocks[b].get_terminator(), JirTerminator::Return(_)) {
                    has_return = true;
                }
                if b != entry {
                    for &p in &all_preds[b] {
                        if !region.contains(&p) {
                            boundary_ok = false;
                            break;
                        }
                    }
                    if !boundary_ok {
                        break;
                    }
                }
                for &eh in &eh_targets_of[b] {
                    if !region.contains(&eh) {
                        boundary_ok = false;
                        break;
                    }
                }
                if !boundary_ok {
                    break;
                }
                for &s in &normal_succs[b] {
                    if !region.contains(&s) {
                        normal_exits.insert(s);
                    }
                }
            }
            if !boundary_ok || normal_exits.len() > 1 {
                continue;
            }

            let exit_target = normal_exits.iter().next().copied();
            if exit_target.is_some() && has_return {
                continue;
            }

            let mut region_used: BTreeSet<LocalId> = BTreeSet::new();
            let mut region_defs: BTreeSet<LocalId> = BTreeSet::new();
            for &b in &region {
                Self::collect_block_locals(&blocks[b], &mut region_used, &mut region_defs);
            }

            let ret_local = if let Some(exit_idx) = exit_target {
                let modified_live_out: Vec<LocalId> = region_defs
                    .iter()
                    .copied()
                    .filter(|l| live_in[exit_idx].contains(l))
                    .collect();
                if modified_live_out.len() > 1 {
                    continue;
                }
                modified_live_out.first().copied()
            } else {
                None
            };

            let mut needed_in: BTreeSet<LocalId> = live_in[entry]
                .iter()
                .copied()
                .filter(|l| region_used.contains(l) || ret_local == Some(*l))
                .collect();
            if let Some(rl) = ret_local
                && live_in[entry].contains(&rl)
            {
                needed_in.insert(rl);
            }

            let live_in_locals: Vec<LocalId> = needed_in.into_iter().collect();
            let param_slots: u16 = live_in_locals
                .iter()
                .map(|l| local_types.get(l).map(|t| t.get_slot_size()).unwrap_or(1))
                .sum();
            if param_slots > 240 {
                continue;
            }

            let score = region_stmts.abs_diff(target_stmts);
            let take = match &best {
                None => true,
                Some(prev) => score < prev.score,
            };
            if take {
                best = Some(Candidate {
                    entry,
                    region,
                    exit_target,
                    ret_local,
                    live_in_locals,
                    score,
                });
            }
        }

        let cand = best?;
        let helper_id = *helper_counter;
        *helper_counter += 1;
        let helper_name = format!("__g2b_outline_{helper_id}");

        let ret_ty = if cand.exit_target.is_some() {
            cand.ret_local
                .and_then(|l| local_types.get(&l).cloned())
                .unwrap_or(JavaType::Void)
        } else {
            method.get_signature().get_return_type().clone()
        };

        let helper = Self::build_subgraph_helper(
            &helper_name,
            is_interface,
            method,
            &cand.region,
            cand.entry,
            cand.exit_target.map(|i| blocks[i].get_id()),
            cand.ret_local,
            &cand.live_in_locals,
            &ret_ty,
            &local_types,
        );

        let reduced = Self::rewrite_caller_for_subgraph(
            owner_internal,
            &helper_name,
            helper.get_signature(),
            method,
            &cand.region,
            cand.entry,
            cand.exit_target.map(|i| blocks[i].get_id()),
            cand.ret_local,
            &cand.live_in_locals,
            &local_types,
        );

        Some((reduced, helper))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_subgraph_helper(
        helper_name: &str,
        is_interface: bool,
        method: &JirMethod,
        region: &BTreeSet<usize>,
        entry: usize,
        exit_bid: Option<BlockId>,
        ret_local: Option<LocalId>,
        live_in_locals: &[LocalId],
        ret_ty: &JavaType,
        local_types: &HashMap<LocalId, JavaType>,
    ) -> JirMethod {
        let blocks = method.get_blocks();
        let mut ordered_blocks: Vec<usize> = Vec::with_capacity(region.len());
        ordered_blocks.push(entry);
        for &b in region {
            if b != entry {
                ordered_blocks.push(b);
            }
        }

        let mut old_bid_to_new: HashMap<BlockId, BlockId> = HashMap::new();
        for (new_idx, &old_idx) in ordered_blocks.iter().enumerate() {
            old_bid_to_new.insert(blocks[old_idx].get_id(), BlockId(new_idx as u32));
        }
        let synth_exit_bid = exit_bid.map(|_| BlockId(ordered_blocks.len() as u32));
        if let (Some(old_x), Some(new_x)) = (exit_bid, synth_exit_bid) {
            old_bid_to_new.insert(old_x, new_x);
        }

        let mut all_locals_used: BTreeSet<LocalId> = BTreeSet::new();
        let mut dummy_defs: BTreeSet<LocalId> = BTreeSet::new();
        for &b in &ordered_blocks {
            Self::collect_block_locals(&blocks[b], &mut all_locals_used, &mut dummy_defs);
        }
        all_locals_used.extend(dummy_defs);
        if let Some(rl) = ret_local {
            all_locals_used.insert(rl);
        }

        let mut helper_locals: Vec<JirLocal> = Vec::new();
        let mut old_loc_to_new: HashMap<LocalId, LocalId> = HashMap::new();
        let mut param_types: Vec<JavaType> = Vec::with_capacity(live_in_locals.len());

        for (i, &old_l) in live_in_locals.iter().enumerate() {
            let ty = local_types.get(&old_l).cloned().unwrap_or(JavaType::Int);
            let new_id = LocalId(helper_locals.len() as u32);
            helper_locals.push(JirLocal::new(new_id, format!("p{i}"), ty.clone(), true));
            old_loc_to_new.insert(old_l, new_id);
            param_types.push(ty);
        }
        for old_l in all_locals_used {
            if old_loc_to_new.contains_key(&old_l) {
                continue;
            }
            let ty = local_types.get(&old_l).cloned().unwrap_or(JavaType::Int);
            let new_id = LocalId(helper_locals.len() as u32);
            helper_locals.push(JirLocal::new(new_id, format!("l{}", new_id.0), ty, false));
            old_loc_to_new.insert(old_l, new_id);
        }

        let mut helper_blocks: Vec<JirBlock> = Vec::with_capacity(ordered_blocks.len() + 1);
        for (new_idx, &old_idx) in ordered_blocks.iter().enumerate() {
            let mut blk = blocks[old_idx].clone();
            blk.set_id(BlockId(new_idx as u32));
            Self::remap_block(&mut blk, &old_loc_to_new, &old_bid_to_new);
            let new_catch = blk
                .get_exception_catch_local()
                .and_then(|l| old_loc_to_new.get(&l).copied());
            let mut rebuilt = JirBlock::new(
                blk.get_id(),
                blk.get_source_va(),
                blk.get_stmts().to_vec(),
                blk.get_terminator().clone(),
            );
            rebuilt = rebuilt.with_exception_catch(new_catch);
            helper_blocks.push(rebuilt);
        }

        if let Some(new_x) = synth_exit_bid {
            let ret_term = match ret_local {
                Some(rl) => {
                    let mapped = old_loc_to_new[&rl];
                    JirTerminator::Return(Some(JirExpr::Local(mapped, ret_ty.clone())))
                }
                None => JirTerminator::Return(None),
            };
            helper_blocks.push(JirBlock::new(new_x, 0, Vec::new(), ret_term));
        }

        let mut helper_handlers: Vec<JirExceptionHandler> = Vec::new();
        for h in method.get_exception_handlers() {
            if let (Some(&nt), Some(&nh)) = (
                old_bid_to_new.get(&h.get_try_block()),
                old_bid_to_new.get(&h.get_handler_block()),
            ) && synth_exit_bid != Some(nt)
                && synth_exit_bid != Some(nh)
            {
                helper_handlers.push(JirExceptionHandler::new(
                    nt,
                    nh,
                    h.get_catch_type().map(|s| s.to_string()),
                ));
            }
        }

        let access = if is_interface { 0x0009 } else { 0x000a };
        let sig = MethodSignature::new(param_types, ret_ty.clone(), true);
        JirMethod::new(
            helper_name.to_string(),
            sig,
            access,
            blocks[entry].get_source_va(),
            helper_locals,
            helper_blocks,
            helper_handlers,
            method.needs_jdk_bridge(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn rewrite_caller_for_subgraph(
        owner_internal: &str,
        helper_name: &str,
        helper_sig: &MethodSignature,
        method: &JirMethod,
        region: &BTreeSet<usize>,
        entry: usize,
        exit_bid: Option<BlockId>,
        ret_local: Option<LocalId>,
        live_in_locals: &[LocalId],
        local_types: &HashMap<LocalId, JavaType>,
    ) -> JirMethod {
        let mut new_locals = method.get_locals().to_vec();
        let ret_ty = helper_sig.get_return_type().clone();

        let (call_dst, new_term) = if let Some(x_bid) = exit_bid {
            (ret_local, JirTerminator::Goto(x_bid))
        } else if ret_ty == JavaType::Void {
            (None, JirTerminator::Return(None))
        } else {
            let tmp_id = LocalId(
                new_locals
                    .iter()
                    .map(|l| l.get_id().0)
                    .max()
                    .map(|m| m + 1)
                    .unwrap_or(0),
            );
            new_locals.push(JirLocal::new(
                tmp_id,
                format!("out_ret_{}", tmp_id.0),
                ret_ty.clone(),
                false,
            ));
            (
                Some(tmp_id),
                JirTerminator::Return(Some(JirExpr::Local(tmp_id, ret_ty.clone()))),
            )
        };

        let args: Vec<JirExpr> = live_in_locals
            .iter()
            .map(|&l| {
                let ty = local_types.get(&l).cloned().unwrap_or(JavaType::Int);
                JirExpr::Local(l, ty)
            })
            .collect();

        let call_stmt = JirStmt::Invoke {
            dst: call_dst,
            kind: InvokeKind::Static,
            owner: owner_internal.to_string(),
            name: helper_name.to_string(),
            desc: helper_sig.get_descriptor(),
            args,
            return_type: ret_ty,
        };

        let mut kept_blocks: Vec<JirBlock> = Vec::new();
        let mut old_bid_to_new: HashMap<BlockId, BlockId> = HashMap::new();
        for (i, blk) in method.get_blocks().iter().enumerate() {
            if region.contains(&i) && i != entry {
                continue;
            }
            let new_bid = BlockId(kept_blocks.len() as u32);
            old_bid_to_new.insert(blk.get_id(), new_bid);
            if i == entry {
                kept_blocks.push(
                    JirBlock::new(
                        new_bid,
                        blk.get_source_va(),
                        vec![call_stmt.clone()],
                        new_term.clone(),
                    )
                    .with_exception_catch(blk.get_exception_catch_local()),
                );
            } else {
                let mut cloned = blk.clone();
                cloned.set_id(new_bid);
                kept_blocks.push(cloned);
            }
        }

        let empty_loc_map: HashMap<LocalId, LocalId> = HashMap::new();
        for blk in &mut kept_blocks {
            Self::remap_block(blk, &empty_loc_map, &old_bid_to_new);
        }

        let mut kept_handlers: Vec<JirExceptionHandler> = Vec::new();
        let entry_old_bid = method.get_blocks()[entry].get_id();
        for h in method.get_exception_handlers() {
            if h.get_try_block() == entry_old_bid || h.get_handler_block() == entry_old_bid {
                continue;
            }
            if let (Some(&nt), Some(&nh)) = (
                old_bid_to_new.get(&h.get_try_block()),
                old_bid_to_new.get(&h.get_handler_block()),
            ) {
                kept_handlers.push(JirExceptionHandler::new(
                    nt,
                    nh,
                    h.get_catch_type().map(|s| s.to_string()),
                ));
            }
        }

        JirMethod::new(
            method.get_name().to_string(),
            method.get_signature().clone(),
            method.get_access_flags(),
            method.get_source_va(),
            new_locals,
            kept_blocks,
            kept_handlers,
            method.needs_jdk_bridge(),
        )
    }

    fn try_outline_giant_block(
        owner_internal: &str,
        is_interface: bool,
        method: &JirMethod,
        helper_counter: &mut usize,
    ) -> Option<(JirMethod, JirMethod)> {
        let blocks = method.get_blocks();
        let (target_idx, target_blk) = blocks
            .iter()
            .enumerate()
            .max_by_key(|(_, b)| b.get_stmts().len())?;
        let stmts = target_blk.get_stmts();
        let effective_len = stmts
            .iter()
            .position(|s| matches!(s, JirStmt::DiagnosticStub { .. }))
            .unwrap_or(stmts.len());
        if effective_len < 12 {
            return None;
        }

        let bid_to_idx: HashMap<BlockId, usize> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let local_types: HashMap<LocalId, JavaType> = method
            .get_locals()
            .iter()
            .map(|l| (l.get_id(), l.get_java_type().clone()))
            .collect();
        let Liveness {
            live_out,
            eh_live_in,
            ..
        } = Liveness::for_outlining(method, &bid_to_idx);

        let mut live_after: Vec<HashSet<LocalId>> = vec![HashSet::new(); effective_len + 1];
        let mut cur: HashSet<LocalId> = live_out[target_idx].clone();
        target_blk.get_terminator().collect_uses(&mut cur);
        live_after[effective_len] = cur.clone();
        for i in (0..effective_len).rev() {
            let (uses, def) = Self::stmt_uses_def(&stmts[i]);
            if let Some(d) = def {
                cur.remove(&d);
            }
            cur.extend(uses);
            cur.extend(eh_live_in[target_idx].iter().copied());
            live_after[i] = cur.clone();
        }

        let term_is_tail_exit = matches!(
            target_blk.get_terminator(),
            JirTerminator::Return(_) | JirTerminator::ThrowNew { .. } | JirTerminator::Rethrow(_)
        );

        let mut best_slice: Option<(usize, usize, Option<LocalId>, Vec<LocalId>)> = None;
        let min_len = (effective_len / 5).max(6);
        let max_len = (effective_len * 3 / 4).max(min_len);
        let desired_len = effective_len / 2;

        let mut candidate_starts: Vec<usize> =
            vec![0, effective_len / 4, effective_len / 2, effective_len / 3];
        candidate_starts.sort_unstable();
        candidate_starts.dedup();

        for &start in &candidate_starts {
            if start >= effective_len {
                continue;
            }
            let end_min = (start + min_len).min(effective_len);
            let end_max = (start + max_len).min(effective_len);
            if end_min > end_max || end_min - start < min_len {
                continue;
            }
            let step = ((end_max - end_min) / 24).max(1);
            let mut end = end_min;
            while end <= end_max {
                if Self::slice_has_unsafe_special(&stmts[start..end]) {
                    break;
                }
                let mut defs: BTreeSet<LocalId> = BTreeSet::new();
                let mut uses_before_def: BTreeSet<LocalId> = BTreeSet::new();
                for s in &stmts[start..end] {
                    let (u, d) = Self::stmt_uses_def(s);
                    for loc in u {
                        if !defs.contains(&loc) {
                            uses_before_def.insert(loc);
                        }
                    }
                    if let Some(dl) = d {
                        defs.insert(dl);
                    }
                }
                let eh_conflict = defs.iter().any(|d| eh_live_in[target_idx].contains(d));
                if !eh_conflict {
                    let mod_live_out: Vec<LocalId> = defs
                        .iter()
                        .copied()
                        .filter(|d| live_after[end].contains(d))
                        .collect();
                    if mod_live_out.len() <= 1 {
                        let ret_loc = mod_live_out.first().copied();
                        let in_locals: Vec<LocalId> = uses_before_def.into_iter().collect();
                        let param_slots: u16 = in_locals
                            .iter()
                            .map(|l| local_types.get(l).map(|t| t.get_slot_size()).unwrap_or(1))
                            .sum();
                        if param_slots <= 240 {
                            let len = end - start;
                            let better = match &best_slice {
                                None => true,
                                Some((bs, be, _, _)) => {
                                    len.abs_diff(desired_len) < (be - bs).abs_diff(desired_len)
                                }
                            };
                            if better {
                                best_slice = Some((start, end, ret_loc, in_locals));
                            }
                        }
                    }
                }
                if end == end_max {
                    break;
                }
                end = (end + step).min(end_max);
            }
        }

        if let Some((start, end, ret_loc, in_locals)) = best_slice {
            let helper_id = *helper_counter;
            *helper_counter += 1;
            let helper_name = format!("__g2b_outline_{helper_id}");
            let ret_ty = ret_loc
                .and_then(|l| local_types.get(&l).cloned())
                .unwrap_or(JavaType::Void);

            let mut helper_locals: Vec<JirLocal> = Vec::new();
            let mut old_to_new: HashMap<LocalId, LocalId> = HashMap::new();
            let mut param_types: Vec<JavaType> = Vec::with_capacity(in_locals.len());
            for (i, &l) in in_locals.iter().enumerate() {
                let ty = local_types.get(&l).cloned().unwrap_or(JavaType::Int);
                let nid = LocalId(helper_locals.len() as u32);
                helper_locals.push(JirLocal::new(nid, format!("p{i}"), ty.clone(), true));
                old_to_new.insert(l, nid);
                param_types.push(ty);
            }
            let mut all_slice_locals: BTreeSet<LocalId> = BTreeSet::new();
            for s in &stmts[start..end] {
                let (u, d) = Self::stmt_uses_def(s);
                all_slice_locals.extend(u);
                if let Some(dl) = d {
                    all_slice_locals.insert(dl);
                }
            }
            if let Some(rl) = ret_loc {
                all_slice_locals.insert(rl);
            }
            for l in all_slice_locals {
                if old_to_new.contains_key(&l) {
                    continue;
                }
                let ty = local_types.get(&l).cloned().unwrap_or(JavaType::Int);
                let nid = LocalId(helper_locals.len() as u32);
                helper_locals.push(JirLocal::new(nid, format!("l{}", nid.0), ty, false));
                old_to_new.insert(l, nid);
            }

            let mut helper_stmts = stmts[start..end].to_vec();
            let empty_bid_map: HashMap<BlockId, BlockId> = HashMap::new();
            let helper_term = match ret_loc {
                Some(rl) => JirTerminator::Return(Some(JirExpr::Local(rl, ret_ty.clone()))),
                None => JirTerminator::Return(None),
            };
            let mut helper_blk = JirBlock::new(
                BlockId(0),
                target_blk.get_source_va(),
                std::mem::take(&mut helper_stmts),
                helper_term,
            );
            Self::remap_block(&mut helper_blk, &old_to_new, &empty_bid_map);

            let access = if is_interface { 0x0009 } else { 0x000a };
            let helper_sig = MethodSignature::new(param_types, ret_ty.clone(), true);
            let helper = JirMethod::new(
                helper_name.clone(),
                helper_sig.clone(),
                access,
                target_blk.get_source_va(),
                helper_locals,
                vec![helper_blk],
                Vec::new(),
                method.needs_jdk_bridge(),
            );

            let args: Vec<JirExpr> = in_locals
                .iter()
                .map(|&l| {
                    let ty = local_types.get(&l).cloned().unwrap_or(JavaType::Int);
                    JirExpr::Local(l, ty)
                })
                .collect();
            let call_stmt = JirStmt::Invoke {
                dst: ret_loc,
                kind: InvokeKind::Static,
                owner: owner_internal.to_string(),
                name: helper_name,
                desc: helper_sig.get_descriptor(),
                args,
                return_type: ret_ty,
            };

            let mut new_blocks = blocks.to_vec();
            let mut replaced = Vec::with_capacity(stmts.len() - (end - start) + 1);
            replaced.extend_from_slice(&stmts[..start]);
            replaced.push(call_stmt);
            replaced.extend_from_slice(&stmts[end..]);
            *new_blocks[target_idx].get_stmts_mut() = replaced;

            let reduced = JirMethod::new(
                method.get_name().to_string(),
                method.get_signature().clone(),
                method.get_access_flags(),
                method.get_source_va(),
                method.get_locals().to_vec(),
                new_blocks,
                method.get_exception_handlers().to_vec(),
                method.needs_jdk_bridge(),
            );
            return Some((reduced, helper));
        }

        if term_is_tail_exit && effective_len == stmts.len() && eh_live_in[target_idx].is_empty() {
            let mid = effective_len / 2;
            if !Self::slice_has_unsafe_special(&stmts[mid..]) {
                let mut tail_in: Vec<LocalId> = live_after[mid].iter().copied().collect();
                tail_in.sort_unstable();
                let param_slots: u16 = tail_in
                    .iter()
                    .map(|l| local_types.get(l).map(|t| t.get_slot_size()).unwrap_or(1))
                    .sum();
                if param_slots <= 240 {
                    let helper_id = *helper_counter;
                    *helper_counter += 1;
                    let helper_name = format!("__g2b_outline_{helper_id}");
                    let ret_ty = method.get_signature().get_return_type().clone();

                    let mut helper_locals: Vec<JirLocal> = Vec::new();
                    let mut old_to_new: HashMap<LocalId, LocalId> = HashMap::new();
                    let mut param_types: Vec<JavaType> = Vec::with_capacity(tail_in.len());
                    for (i, &l) in tail_in.iter().enumerate() {
                        let ty = local_types.get(&l).cloned().unwrap_or(JavaType::Int);
                        let nid = LocalId(helper_locals.len() as u32);
                        helper_locals.push(JirLocal::new(nid, format!("p{i}"), ty.clone(), true));
                        old_to_new.insert(l, nid);
                        param_types.push(ty);
                    }
                    let mut all_tail_locals: BTreeSet<LocalId> = BTreeSet::new();
                    for s in &stmts[mid..] {
                        let (u, d) = Self::stmt_uses_def(s);
                        all_tail_locals.extend(u);
                        if let Some(dl) = d {
                            all_tail_locals.insert(dl);
                        }
                    }
                    let mut term_uses: HashSet<LocalId> = HashSet::new();
                    target_blk.get_terminator().collect_uses(&mut term_uses);
                    all_tail_locals.extend(term_uses);
                    for l in all_tail_locals {
                        if old_to_new.contains_key(&l) {
                            continue;
                        }
                        let ty = local_types.get(&l).cloned().unwrap_or(JavaType::Int);
                        let nid = LocalId(helper_locals.len() as u32);
                        helper_locals.push(JirLocal::new(nid, format!("l{}", nid.0), ty, false));
                        old_to_new.insert(l, nid);
                    }

                    let mut helper_blk = JirBlock::new(
                        BlockId(0),
                        target_blk.get_source_va(),
                        stmts[mid..].to_vec(),
                        target_blk.get_terminator().clone(),
                    );
                    let empty_bid_map: HashMap<BlockId, BlockId> = HashMap::new();
                    Self::remap_block(&mut helper_blk, &old_to_new, &empty_bid_map);

                    let access = if is_interface { 0x0009 } else { 0x000a };
                    let helper_sig = MethodSignature::new(param_types, ret_ty.clone(), true);
                    let helper = JirMethod::new(
                        helper_name.clone(),
                        helper_sig.clone(),
                        access,
                        target_blk.get_source_va(),
                        helper_locals,
                        vec![helper_blk],
                        Vec::new(),
                        method.needs_jdk_bridge(),
                    );

                    let mut new_locals = method.get_locals().to_vec();
                    let (call_dst, new_term) = if ret_ty == JavaType::Void {
                        (None, JirTerminator::Return(None))
                    } else {
                        let tmp_id = LocalId(
                            new_locals
                                .iter()
                                .map(|l| l.get_id().0)
                                .max()
                                .map(|m| m + 1)
                                .unwrap_or(0),
                        );
                        new_locals.push(JirLocal::new(
                            tmp_id,
                            format!("out_ret_{}", tmp_id.0),
                            ret_ty.clone(),
                            false,
                        ));
                        (
                            Some(tmp_id),
                            JirTerminator::Return(Some(JirExpr::Local(tmp_id, ret_ty.clone()))),
                        )
                    };

                    let args: Vec<JirExpr> = tail_in
                        .iter()
                        .map(|&l| {
                            let ty = local_types.get(&l).cloned().unwrap_or(JavaType::Int);
                            JirExpr::Local(l, ty)
                        })
                        .collect();
                    let call_stmt = JirStmt::Invoke {
                        dst: call_dst,
                        kind: InvokeKind::Static,
                        owner: owner_internal.to_string(),
                        name: helper_name,
                        desc: helper_sig.get_descriptor(),
                        args,
                        return_type: ret_ty,
                    };

                    let mut new_blocks = blocks.to_vec();
                    let mut prefix = stmts[..mid].to_vec();
                    prefix.push(call_stmt);
                    *new_blocks[target_idx].get_stmts_mut() = prefix;
                    new_blocks[target_idx].set_terminator(new_term);

                    let reduced = JirMethod::new(
                        method.get_name().to_string(),
                        method.get_signature().clone(),
                        method.get_access_flags(),
                        method.get_source_va(),
                        new_locals,
                        new_blocks,
                        method.get_exception_handlers().to_vec(),
                        method.needs_jdk_bridge(),
                    );
                    return Some((reduced, helper));
                }
            }
        }

        None
    }

    fn compute_dominators(n: usize, preds: &[Vec<usize>]) -> Vec<HashSet<usize>> {
        let all: HashSet<usize> = (0..n).collect();
        let mut doms: Vec<HashSet<usize>> = vec![all; n];
        doms[0] = [0].into_iter().collect();

        loop {
            let mut changed = false;
            for b in 1..n {
                if preds[b].is_empty() {
                    if doms[b].len() != 1 || !doms[b].contains(&b) {
                        doms[b] = [b].into_iter().collect();
                        changed = true;
                    }
                    continue;
                }
                let mut iter = preds[b].iter().copied();
                let first = iter.next().unwrap();
                let mut new_dom = doms[first].clone();
                for p in iter {
                    new_dom.retain(|x| doms[p].contains(x));
                }
                new_dom.insert(b);
                if new_dom != doms[b] {
                    doms[b] = new_dom;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        doms
    }

    fn block_has_unsafe_special(blk: &JirBlock) -> bool {
        Self::slice_has_unsafe_special(blk.get_stmts())
    }

    fn slice_has_unsafe_special(stmts: &[JirStmt]) -> bool {
        stmts.iter().any(|s| {
            matches!(
                s,
                JirStmt::Invoke {
                    kind: InvokeKind::Special,
                    ..
                }
            )
        })
    }

    fn collect_block_locals(
        blk: &JirBlock,
        uses: &mut BTreeSet<LocalId>,
        defs: &mut BTreeSet<LocalId>,
    ) {
        if let Some(c) = blk.get_exception_catch_local() {
            defs.insert(c);
        }
        for stmt in blk.get_stmts() {
            stmt.collect_uses(uses);
            defs.extend(stmt.defined_local());
        }
        blk.get_terminator().collect_uses(uses);
    }

    fn stmt_uses_def(stmt: &JirStmt) -> (HashSet<LocalId>, Option<LocalId>) {
        let mut uses = HashSet::new();
        stmt.collect_uses(&mut uses);
        (uses, stmt.defined_local())
    }

    fn remap_block(
        blk: &mut JirBlock,
        loc_map: &HashMap<LocalId, LocalId>,
        bid_map: &HashMap<BlockId, BlockId>,
    ) {
        for stmt in blk.get_stmts_mut() {
            Self::remap_stmt(stmt, loc_map);
        }
        let mut term = blk.get_terminator().clone();
        Self::remap_term(&mut term, loc_map, bid_map);
        blk.set_terminator(term);
    }

    fn remap_stmt(stmt: &mut JirStmt, loc_map: &HashMap<LocalId, LocalId>) {
        let map_id = |id: &mut LocalId| {
            if let Some(&n) = loc_map.get(id) {
                *id = n;
            }
        };
        match stmt {
            JirStmt::Assign { dst, expr } => {
                map_id(dst);
                Self::remap_expr(expr, loc_map);
            }
            JirStmt::StoreStatic { value, .. } => Self::remap_expr(value, loc_map),
            JirStmt::StoreField { object, value, .. } => {
                Self::remap_expr(object, loc_map);
                Self::remap_expr(value, loc_map);
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::remap_expr(array, loc_map);
                Self::remap_expr(index, loc_map);
                Self::remap_expr(value, loc_map);
            }
            JirStmt::Invoke { dst, args, .. } | JirStmt::NewInstance { dst, args, .. } => {
                if let Some(d) = dst {
                    map_id(d);
                }
                for a in args {
                    Self::remap_expr(a, loc_map);
                }
            }
            JirStmt::StringConcat { dst, args, .. } => {
                map_id(dst);
                for a in args {
                    Self::remap_expr(a, loc_map);
                }
            }
            JirStmt::DiagnosticStub { .. } => {}
        }
    }

    fn remap_expr(expr: &mut JirExpr, loc_map: &HashMap<LocalId, LocalId>) {
        match expr {
            JirExpr::Local(id, _) => {
                if let Some(&n) = loc_map.get(id) {
                    *id = n;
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
            } => Self::remap_expr(object, loc_map),
            JirExpr::LoadArray { array, index, .. } => {
                Self::remap_expr(array, loc_map);
                Self::remap_expr(index, loc_map);
            }
            JirExpr::LoadUtf16CharLE {
                byte_array,
                byte_index,
            } => {
                Self::remap_expr(byte_array, loc_map);
                Self::remap_expr(byte_index, loc_map);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::remap_expr(lhs, loc_map);
                Self::remap_expr(rhs, loc_map);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::remap_expr(lhs, loc_map);
                Self::remap_expr(rhs, loc_map);
                Self::remap_expr(true_val, loc_map);
                Self::remap_expr(false_val, loc_map);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    Self::remap_expr(a, loc_map);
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

    fn remap_term(
        term: &mut JirTerminator,
        loc_map: &HashMap<LocalId, LocalId>,
        bid_map: &HashMap<BlockId, BlockId>,
    ) {
        let map_bid = |b: &mut BlockId| {
            if let Some(&nb) = bid_map.get(b) {
                *b = nb;
            }
        };
        match term {
            JirTerminator::Goto(t) => map_bid(t),
            JirTerminator::CondBranch {
                lhs,
                rhs,
                true_target,
                false_target,
                ..
            } => {
                Self::remap_expr(lhs, loc_map);
                Self::remap_expr(rhs, loc_map);
                map_bid(true_target);
                map_bid(false_target);
            }
            JirTerminator::TableSwitch {
                index,
                targets,
                default_target,
                ..
            } => {
                Self::remap_expr(index, loc_map);
                for t in targets {
                    map_bid(t);
                }
                map_bid(default_target);
            }
            JirTerminator::LookupSwitch {
                key,
                cases,
                default_target,
            } => {
                Self::remap_expr(key, loc_map);
                for (_, b) in cases {
                    map_bid(b);
                }
                map_bid(default_target);
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::remap_expr(e, loc_map);
            }
            JirTerminator::Return(None) | JirTerminator::ThrowNew { .. } => {}
        }
    }
}
