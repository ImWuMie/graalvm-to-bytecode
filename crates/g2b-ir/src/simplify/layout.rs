//! Choose JVM fallthrough edges and lay out protected blocks and their handlers.
use super::*;

impl CfgSimplifyPass {
    /// Turn a diamond with a common initialization and/or a common load
    /// into a one-sided guard. Neither arm may have any other entry. Only
    /// local constants can move before the condition and only if they are
    /// invisible to the condition and to any handler of the condition.
    pub(super) fn factor_diamond_assignments(method: &mut JirMethod) -> bool {
        let blocks = method.get_blocks();
        let ids: HashMap<_, _> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let preds = Self::compute_pred_counts(blocks);
        let handlers: HashSet<_> = method
            .get_exception_handlers()
            .iter()
            .map(JirExceptionHandler::get_handler_block)
            .collect();
        let sigs = Self::build_try_signatures(method);
        let mut edits = Vec::new();
        for (i, b) in blocks.iter().enumerate() {
            let JirTerminator::CondBranch {
                lhs,
                rhs,
                true_target: a,
                false_target: c,
                ..
            } = b.get_terminator()
            else {
                continue;
            };
            if a == c
                || [a, c]
                    .iter()
                    .any(|&id| preds.get(id) != Some(&1) || handlers.contains(id))
            {
                continue;
            }
            let (Some(&left), Some(&right)) = (ids.get(a), ids.get(c)) else {
                continue;
            };
            if left == 0 || right == 0 || left == i || right == i {
                continue;
            }
            let JirTerminator::Goto(next) = blocks[left].get_terminator() else {
                continue;
            };
            let Some(&join) = ids.get(next) else {
                continue;
            };
            if join == 0
                || join == i
                || handlers.contains(next)
                || preds.get(next) != Some(&2)
                || blocks[right].get_terminator() != blocks[left].get_terminator()
                || sigs.get(a) != sigs.get(c)
                || sigs.get(a) != sigs.get(next)
            {
                continue;
            }
            let x = blocks[left].get_stmts();
            let y = blocks[right].get_stmts();
            let min = x.len().min(y.len());
            if min == 0 || x.len() == y.len() {
                continue;
            }
            let mut prefix = 0;
            if !sigs.contains_key(&b.get_id()) {
                while prefix < min && x[prefix] == y[prefix] {
                    let JirStmt::Assign {
                        dst,
                        expr: JirExpr::ConstInt(_) | JirExpr::ConstLong(_) | JirExpr::ConstNull,
                    } = &x[prefix]
                    else {
                        break;
                    };
                    if Self::expr_uses_local(lhs, *dst) || Self::expr_uses_local(rhs, *dst) {
                        break;
                    }
                    prefix += 1;
                }
            }
            let suffix = min - prefix;
            let tail = &x[x.len() - suffix..];
            if tail != &y[y.len() - suffix..]
                || !tail.iter().all(|s| {
                    matches!(
                        s,
                        JirStmt::Assign {
                            expr: JirExpr::LoadStatic { .. }
                                | JirExpr::Local(..)
                                | JirExpr::ConstInt(_)
                                | JirExpr::ConstLong(_)
                                | JirExpr::ConstNull,
                            ..
                        }
                    )
                })
            {
                continue;
            }
            edits.push((i, left, right, join, x[..prefix].to_vec(), tail.to_vec()));
        }
        let changed = !edits.is_empty();
        let blocks = method.get_blocks_mut();
        for (head, left, right, join, prefix, suffix) in edits {
            for idx in [left, right] {
                let arm = blocks[idx].get_stmts_mut();
                arm.truncate(arm.len() - suffix.len());
                arm.drain(..prefix.len());
            }
            blocks[head].get_stmts_mut().extend(prefix);
            blocks[join].get_stmts_mut().splice(0..0, suffix);
        }
        changed
    }

    /// If a handler and an ordinary path share a small epilogue, keeping it
    /// in the handler avoids a jump into the middle of the ordinary path.
    /// Never copy an instruction into or out of an exception region.
    pub(super) fn unshare_handler_tails(method: &mut JirMethod) {
        let blocks = method.get_blocks();
        let id_to_idx: HashMap<_, _> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let covered = Self::build_try_signatures(method);
        let handlers: HashSet<_> = method
            .get_exception_handlers()
            .iter()
            .map(JirExceptionHandler::get_handler_block)
            .collect();
        let mut edits = Vec::new();
        for (i, h) in blocks.iter().enumerate() {
            let JirTerminator::Goto(target) = h.get_terminator() else {
                continue;
            };
            if !handlers.contains(&h.get_id())
                || handlers.contains(target)
                || covered.contains_key(&h.get_id())
                || covered.contains_key(target)
            {
                continue;
            }
            let Some(&j) = id_to_idx.get(target) else {
                continue;
            };
            let tail = &blocks[j];
            if j == 0 || tail.get_stmts().len() > 3 {
                continue;
            }
            let terminal = matches!(
                tail.get_terminator(),
                JirTerminator::Return(_) | JirTerminator::Rethrow(_)
            );
            let forwarding = h.get_stmts().is_empty()
                && matches!(tail.get_terminator(), JirTerminator::Goto(_))
                && tail
                    .get_stmts()
                    .iter()
                    .all(|s| matches!(s, JirStmt::Assign { .. }));
            if terminal || forwarding {
                edits.push((i, tail.get_stmts().to_vec(), tail.get_terminator().clone()));
            }
        }
        for (i, stmts, term) in edits {
            let h = &mut method.get_blocks_mut()[i];
            h.get_stmts_mut().extend(stmts);
            h.set_terminator(term);
        }
    }

    fn is_switch(b: &JirBlock) -> bool {
        matches!(
            b.get_terminator(),
            JirTerminator::LookupSwitch { .. } | JirTerminator::TableSwitch { .. }
        )
    }

    /// Keep a protected loop or diamond contiguous. A terminal slow path
    /// scheduled in the middle of its arms can split one try into many.
    /// Pull a later arm forward only past blocks it does not depend on.
    pub(super) fn group_try_blocks(
        method: &JirMethod,
        order: &mut [usize],
        preds: &[Vec<usize>],
        idom: &[Option<usize>],
    ) {
        let sigs = Self::build_try_signatures(method);
        let blocks = method.get_blocks();
        let signature = |i: usize| sigs.get(&blocks[i].get_id());
        let mut positions = vec![0; order.len()];
        for (p, &b) in order.iter().enumerate() {
            positions[b] = p;
        }
        let mut start = 0;
        while start < order.len() {
            let Some(sig) = signature(order[start]) else {
                start += 1;
                continue;
            };
            let mut end = start + 1;
            let mut cursor = end;
            while cursor < order.len() {
                let i = order[cursor];
                if let Some(other) = signature(i) {
                    if other != sig {
                        break;
                    }
                    if cursor > end {
                        // A jump from another switch arm or an unrelated loop
                        // would turn this into a multi-entry protected range.
                        if !Self::dominates(order[start], i, idom)
                            || preds[i]
                                .iter()
                                .any(|&p| (end..cursor).contains(&positions[p]))
                        {
                            break;
                        }
                        order[end..=cursor].rotate_right(1);
                        for j in end..=cursor {
                            positions[order[j]] = j;
                        }
                    }
                    end += 1;
                }
                cursor += 1;
            }
            start = end;
        }
    }

    /// Catch-only blocks have no normal predecessors.
    /// Place them right after the protected range, in JVM matching order.
    /// A small handler shared by disjoint ranges gets an independent copy,
    /// eliminating jumps from one catch into another.
    pub(super) fn place_local_handlers(
        method: &mut JirMethod,
        order: &mut Vec<usize>,
        ids: &HashMap<BlockId, usize>,
        normal_preds: &[Vec<usize>],
    ) {
        let sigs = Self::build_try_signatures(method);
        let blocks = method.get_blocks();
        let mut case_handlers = HashSet::new();
        let mut groups = Vec::new();
        let mut counts = HashMap::<BlockId, usize>::new();
        let mut start = 0;
        while start < order.len() {
            let Some(sig) = sigs.get(&blocks[order[start]].get_id()) else {
                start += 1;
                continue;
            };
            let mut end = start + 1;
            while end < order.len() && sigs.get(&blocks[order[end]].get_id()) == Some(sig) {
                end += 1;
            }
            // The switch itself may be outside the try. Combining independent
            // arms then introduces jumps into the middle of a try. Give each
            // such arm its own exception-store pad and share the catch body.
            let entries = &order[start..end];
            if let [(h, _)] = sig.as_slice()
                && entries.len() > 1
                && let Some(&hi) = ids.get(h)
                && blocks[hi].get_stmts().is_empty()
                && matches!(blocks[hi].get_terminator(), JirTerminator::Goto(_))
                && let [sw] = normal_preds[entries[0]].as_slice()
                && Self::is_switch(&blocks[*sw])
                && sigs.get(&blocks[*sw].get_id()) != Some(sig)
                && matches!(blocks[entries[0]].get_terminator(), JirTerminator::Goto(_))
                && entries.iter().all(|&i| {
                    normal_preds[i] == [*sw]
                        && blocks[i].get_terminator() == blocks[entries[0]].get_terminator()
                })
            {
                case_handlers.insert(*h);
                *counts.entry(*h).or_default() += entries.len();
                groups.extend((start..end).map(|i| (i, i + 1, sig)));
            } else {
                for (h, _) in sig {
                    *counts.entry(*h).or_default() += 1;
                }
                groups.push((start, end, sig));
            }
            start = end;
        }
        let mut placed = HashSet::new();
        let mut added = Vec::new();
        let mut after = HashMap::<usize, Vec<usize>>::new();
        let mut changed = HashMap::new();
        let mut next = blocks.iter().map(|b| b.get_id().0).max().unwrap_or(0) + 1;
        for (start, end, sig) in groups {
            if Self::is_switch(&blocks[order[end - 1]]) {
                continue;
            }
            for (h, ct) in sig {
                let Some(&hi) = ids.get(h) else { continue };
                let handler = &blocks[hi];
                if hi == 0 || !normal_preds[hi].is_empty() || sigs.contains_key(h) {
                    continue;
                }
                if case_handlers.contains(h) {
                    // Limit the expansion to short store/goto pads.
                    if counts[h] > 64 {
                        continue;
                    }
                } else if !matches!(
                    handler.get_terminator(),
                    JirTerminator::Return(_)
                        | JirTerminator::ThrowNew { .. }
                        | JirTerminator::Rethrow(_)
                ) || counts[h] > 1 && (counts[h] > 4 || handler.get_stmts().len() > 3)
                {
                    continue;
                }
                let idx = if placed.insert(hi) {
                    hi
                } else {
                    let id = BlockId(next);
                    next += 1;
                    let mut copy = handler.clone();
                    copy.set_id(id);
                    for &i in &order[start..end] {
                        changed.insert((blocks[i].get_id(), *h, ct.clone()), id);
                    }
                    added.push(copy);
                    blocks.len() + added.len() - 1
                };
                after.entry(end - 1).or_default().push(idx);
            }
        }
        if placed.is_empty() {
            return;
        }
        let mut result = Vec::with_capacity(order.len() + added.len());
        for (i, &b) in order.iter().enumerate() {
            if !placed.contains(&b) {
                result.push(b);
            }
            if let Some(new) = after.remove(&i) {
                result.extend(new);
            }
        }
        *order = result;
        method.get_blocks_mut().extend(added);
        for h in method.get_exception_handlers_mut() {
            let key = (
                h.get_try_block(),
                h.get_handler_block(),
                h.get_catch_type().map(str::to_owned),
            );
            if let Some(&target) = changed.get(&key) {
                *h = JirExceptionHandler::new(key.0, target, key.2);
            }
        }
    }

    /// An outer catch may cover both the main path and calls made by its
    /// sibling catch bodies. Those entries belong to different lexical
    /// regions. Share the handler body, but give each enclosing catch its
    /// own exception store. Different caught types also need distinct stack
    /// frames. The last store falls through into the body.
    pub(super) fn separate_nested_catches(
        method: &mut JirMethod,
        order: &mut Vec<usize>,
        ids: &HashMap<BlockId, usize>,
        handlers: &HashSet<usize>,
        idom: &[Option<usize>],
    ) {
        if method.get_exception_handlers().len() < 2 {
            return;
        }
        let enclosing = |id: BlockId| {
            let mut i = *ids.get(&id)?;
            loop {
                if handlers.contains(&i) {
                    return Some(i);
                }
                let parent = idom[i]?;
                if parent == i {
                    return None;
                }
                i = parent;
            }
        };
        let context = |e: &JirExceptionHandler| {
            (
                // A catch-all usually represents one finally cleanup, even
                // across the protected catch bodies. Keep its shared entry.
                e.get_catch_type()
                    .and_then(|_| enclosing(e.get_try_block())),
                e.get_catch_type().map(str::to_owned),
            )
        };
        let mut contexts = BTreeMap::<BlockId, BTreeSet<_>>::new();
        let mut protected = HashSet::new();
        for e in method.get_exception_handlers() {
            protected.insert(e.get_try_block());
            contexts
                .entry(e.get_handler_block())
                .or_default()
                .insert(context(e));
        }
        if !contexts.values().any(|v| v.len() > 1) {
            return;
        }
        let mut pads = Vec::new();
        let mut before = HashMap::<usize, Vec<usize>>::new();
        let mut targets = HashMap::new();
        let mut next = method
            .get_blocks()
            .iter()
            .map(|b| b.get_id().0)
            .max()
            .unwrap_or(0)
            + 1;
        let n = method.get_blocks().len();
        for (h, regions) in contexts {
            if regions.len() < 2 || protected.contains(&h) {
                continue;
            }
            let Some(&i) = ids.get(&h) else {
                continue;
            };
            let b = &mut method.get_blocks_mut()[i];
            let Some(slot) = b.get_exception_catch_local() else {
                continue;
            };
            b.set_exception_catch_local(None);
            for region in regions {
                let id = BlockId(next);
                next += 1;
                before.entry(i).or_default().push(n + pads.len());
                targets.insert((h, region), id);
                pads.push(
                    JirBlock::new(id, b.get_source_va(), vec![], JirTerminator::Goto(h))
                        .with_exception_catch(Some(slot)),
                );
            }
        }
        if pads.is_empty() {
            return;
        }
        let mut out = Vec::with_capacity(n + pads.len());
        for &i in order.iter() {
            if let Some(indices) = before.remove(&i) {
                out.extend(indices);
            }
            out.push(i);
        }
        *order = out;
        method.get_blocks_mut().extend(pads);
        for e in method.get_exception_handlers_mut() {
            let t = e.get_try_block();
            if let Some(&target) = targets.get(&(e.get_handler_block(), context(e))) {
                *e = JirExceptionHandler::new(t, target, e.get_catch_type().map(str::to_owned));
            }
        }
    }

    /// Put a self-contained catch before the normal continuation. Otherwise
    /// even a finally-like cleanup after a loop can be mistaken for the tail
    /// of the protected loop. A catch with an ordinary join stays in RPO.
    pub(super) fn place_closed_catches(
        method: &JirMethod,
        order: &mut [usize],
        preds: &[Vec<usize>],
        normal: &[Vec<usize>],
        ids: &HashMap<BlockId, usize>,
        idom: &[Option<usize>],
    ) {
        let handlers: BTreeSet<_> = method
            .get_exception_handlers()
            .iter()
            .filter_map(|h| ids.get(&h.get_handler_block()).copied())
            .collect();
        for h in handlers {
            if normal[h].is_empty() || preds[h].is_empty() {
                continue;
            }
            let mut members = HashSet::new();
            let mut todo = vec![h];
            let mut closed = true;
            while let Some(i) = todo.pop() {
                if !members.insert(i) {
                    continue;
                }
                if !Self::dominates(h, i, idom) {
                    closed = false;
                    break;
                }
                todo.extend(normal[i].iter().copied());
            }
            if !closed {
                continue;
            }
            let mut min = order.len();
            let mut max = 0;
            let mut first = order.len();
            for (idx, b) in order.iter().enumerate() {
                if preds[h].contains(b) {
                    min = min.min(idx);
                    max = max.max(idx);
                }
                if members.contains(b) {
                    first = first.min(idx);
                }
            }
            if Self::is_switch(&method.get_blocks()[order[max]])
                || max + 1 >= first
                || max + 1 - min != preds[h].len()
                || order[first] != h
            {
                continue;
            }
            // An inner catch may also cover calls from outside this handler.
            // Leave its placement to the per-range terminal handler pass.
            order[max + 1..].sort_by_key(|b| !members.contains(b));
        }
    }
}
