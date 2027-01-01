//! Recover the boundaries of protected regions from the per-call native table.
use super::*;

type SlotTypes = HashMap<LocalId, JavaType>;

fn slot_types(method: &JirMethod) -> SlotTypes {
    method
        .get_locals()
        .iter()
        .map(|l| (l.get_id(), l.get_java_type().clone()))
        .collect()
}

// A seemingly plain copy can acquire a checkcast or boxing call in the
// bytecode emitter. Keep those conversions outside any newly joined try.
fn plain_copy(from: &JavaType, to: &JavaType) -> bool {
    from == to
        || (!from.is_reference() && !to.is_reference())
        || (from.is_reference()
            && matches!(to,JavaType::Object(class) if class=="java/lang/Object"))
        || (*from == JavaType::Null && to.is_reference())
}

impl CfgSimplifyPass {
    /// Split mixed catch/normal targets before liveness and slot coloring.
    /// A jump from an explicit slow path must not look like a second definition
    /// of the caught exception. Stale catch annotations have the same problem.
    pub(super) fn separate_handler_entries(method: &mut JirMethod) {
        let handlers: HashSet<_> = method
            .get_exception_handlers()
            .iter()
            .map(|eh| eh.get_handler_block())
            .collect();
        for block in method.get_blocks_mut() {
            if block.get_exception_catch_local().is_some() && !handlers.contains(&block.get_id()) {
                block.set_exception_catch_local(None);
            }
        }
        if handlers.is_empty() {
            return;
        }
        let normal = Self::compute_pred_counts(method.get_blocks());
        let mut next_id = method
            .get_blocks()
            .iter()
            .map(|b| b.get_id().0)
            .max()
            .unwrap_or(0)
            + 1;
        let mut redirects = HashMap::new();
        let mut entries = Vec::new();
        for (index, block) in method.get_blocks_mut().iter_mut().enumerate() {
            let dest = block.get_id();
            if !handlers.contains(&dest) || (index != 0 && !normal.contains_key(&dest)) {
                continue;
            }
            let id = BlockId(next_id);
            next_id += 1;
            entries.push(
                JirBlock::new(id, block.get_source_va(), vec![], JirTerminator::Goto(dest))
                    .with_exception_catch(block.get_exception_catch_local()),
            );
            block.set_exception_catch_local(None);
            redirects.insert(dest, id);
        }
        if entries.is_empty() {
            return;
        }
        method.get_blocks_mut().extend(entries);
        for eh in method.get_exception_handlers_mut() {
            if let Some(&id) = redirects.get(&eh.get_handler_block()) {
                *eh = JirExceptionHandler::new(
                    eh.get_try_block(),
                    id,
                    eh.get_catch_type().map(str::to_owned),
                );
            }
        }
    }

    /// SVM tables protect individual calls. Reconnect the paths between
    /// calls covered by the same ordered handler list, including loop headers.
    /// A gap is eligible only if it can both follow AND reach that region.
    /// No call, allocation, dereference, integer division or explicit throw
    /// can move into a different catch as a result of this pass.
    pub(super) fn connect_try_regions(method: &mut JirMethod, jdk: &crate::JdkSymbols) {
        if method.get_exception_handlers().len() < 2 {
            return;
        }
        let blocks = method.get_blocks();
        let ids: HashMap<_, _> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let signatures = Self::build_try_signatures(method);
        let slots = slot_types(method);
        let mut groups = BTreeMap::new();
        let mut entries = HashSet::new();
        for (id, sig) in &signatures {
            entries.extend(sig.iter().map(|h| h.0));
            if let Some(&i) = ids.get(id) {
                groups.entry(sig).or_insert_with(Vec::new).push(i);
            }
        }
        let mut preds = vec![Vec::new(); blocks.len()];
        let mut succs = vec![Vec::new(); blocks.len()];
        for (i, b) in blocks.iter().enumerate() {
            for t in b.get_terminator().targets() {
                if let Some(&j) = ids.get(&t) {
                    succs[i].push(j);
                    preds[j].push(i);
                }
            }
        }
        let mut additions = HashMap::new();
        for (sig, seeds) in groups {
            if seeds.len() < 2 {
                continue;
            }
            let catches_exceptions_only = Self::only_exception_handlers(sig, jdk);
            let mut safe = HashMap::new();
            let mut visit = |edges: &[Vec<usize>]| {
                let mut seen: HashSet<usize> = HashSet::new();
                let mut queue = seeds.clone();
                while let Some(i) = queue.pop() {
                    for &j in &edges[i] {
                        let b = &blocks[j];
                        if signatures.contains_key(&b.get_id())
                            || entries.contains(&b.get_id())
                            || seen.contains(&j)
                        {
                            continue;
                        }
                        if *safe.entry(j).or_insert_with(|| {
                            Self::can_bridge(
                                b,
                                &preds[j],
                                blocks,
                                &slots,
                                jdk,
                                catches_exceptions_only,
                            )
                        }) {
                            seen.insert(j);
                            queue.push(j);
                        }
                    }
                }
                seen
            };
            let forward = visit(&succs);
            if forward.is_empty() {
                continue;
            }
            let backward = visit(&preds);
            for &i in forward.intersection(&backward) {
                // Leave ambiguous joins between unrelated try regions alone.
                additions
                    .entry(i)
                    .and_modify(|old| *old = None)
                    .or_insert(Some(sig));
            }
        }
        let mut extra = Vec::new();
        for (i, b) in blocks.iter().enumerate() {
            if let Some(Some(sig)) = additions.get(&i) {
                for (h, ct) in sig.iter() {
                    extra.push(JirExceptionHandler::new(b.get_id(), *h, ct.clone()));
                }
            }
        }
        method.get_exception_handlers_mut().extend(extra);
    }

    fn can_bridge(
        block: &JirBlock,
        preds: &[usize],
        blocks: &[JirBlock],
        slots: &SlotTypes,
        jdk: &crate::JdkSymbols,
        exceptions_only: bool,
    ) -> bool {
        let safe = |expr: &JirExpr| Self::gap_expr(expr, slots, jdk, exceptions_only);
        for (i, s) in block.get_stmts().iter().enumerate() {
            match s {
                JirStmt::Assign { dst, expr }
                    if safe(expr)
                        && slots
                            .get(dst)
                            .is_none_or(|to| plain_copy(&expr.get_type(), to)) => {}
                JirStmt::StoreStatic { desc, value, .. }
                    if exceptions_only
                        && value.get_type().get_descriptor() == *desc
                        && safe(value) => {}
                JirStmt::Assign {
                    dst,
                    expr:
                        JirExpr::CheckCast {
                            expr,
                            class_name,
                            java_type,
                        },
                } if i == 0
                    && safe(expr)
                    && slots.get(dst).is_none_or(|to| plain_copy(java_type, to))
                    && preds.len() == 1
                    && matches!(expr.as_ref(),JirExpr::Local(id,_)
                        if Self::match_instanceof_branch(blocks[preds[0]].get_terminator(),*id)
                            .is_some_and(|(ty,success,_)|ty==*class_name && success==block.get_id())) =>
                    {}
                _ => return false,
            }
        }
        match block.get_terminator() {
            JirTerminator::Goto(_) => true,
            JirTerminator::CondBranch { lhs, rhs, .. } => safe(lhs) && safe(rhs),
            _ => false,
        }
    }

    fn gap_expr(
        expr: &JirExpr,
        slots: &SlotTypes,
        jdk: &crate::JdkSymbols,
        exceptions_only: bool,
    ) -> bool {
        match expr {
            JirExpr::Local(id, ty) => slots.get(id).is_none_or(|from| plain_copy(from, ty)),
            JirExpr::ConstInt(_)
            | JirExpr::ConstLong(_)
            | JirExpr::ConstFloat(_)
            | JirExpr::ConstDouble(_)
            | JirExpr::ConstNull => true,
            // Resolution and class-initialization failures are Errors. Never
            // bridge across these when the target handler can catch an Error.
            JirExpr::LoadStatic {
                desc, java_type, ..
            } => exceptions_only && plain_copy(&JavaType::from_descriptor(desc), java_type),
            JirExpr::ConstString(_) | JirExpr::ConstClass(_) => exceptions_only,
            JirExpr::InstanceOf { expr, class_name } => {
                (exceptions_only || jdk.is_public_class(class_name))
                    && Self::gap_expr(expr, slots, jdk, exceptions_only)
            }
            JirExpr::Unary { operand, .. } => Self::gap_expr(operand, slots, jdk, exceptions_only),
            JirExpr::Binary {
                op,
                lhs,
                rhs,
                java_type,
            } => {
                (!matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    || matches!(java_type, JavaType::Double | JavaType::Float))
                    && Self::gap_expr(lhs, slots, jdk, exceptions_only)
                    && Self::gap_expr(rhs, slots, jdk, exceptions_only)
            }
            _ => false,
        }
    }

    /// A conditional with two protected arms is a single entry into the
    /// try. Keep any preceding instructions outside it: even evaluating
    /// the length of an array could otherwise change which exception wins.
    pub(super) fn include_try_decisions(method: &mut JirMethod, jdk: &crate::JdkSymbols) {
        if method.get_exception_handlers().len() < 2 {
            return;
        }
        let sigs = Self::build_try_signatures(method);
        let handlers: HashSet<_> = method
            .get_exception_handlers()
            .iter()
            .map(JirExceptionHandler::get_handler_block)
            .collect();
        let mut next = method
            .get_blocks()
            .iter()
            .map(|b| b.get_id().0)
            .max()
            .unwrap_or(0)
            + 1;
        let slots = slot_types(method);
        let mut new_blocks = Vec::new();
        let mut extra = Vec::new();
        for b in method.get_blocks_mut() {
            if sigs.contains_key(&b.get_id()) || handlers.contains(&b.get_id()) {
                continue;
            }
            let JirTerminator::CondBranch {
                lhs,
                rhs,
                true_target,
                false_target,
                ..
            } = b.get_terminator()
            else {
                continue;
            };
            let Some(sig) = sigs.get(true_target) else {
                continue;
            };
            if true_target == false_target
                || sigs.get(false_target) != Some(sig)
                || !Self::gap_expr(lhs, &slots, jdk, false)
                || !Self::gap_expr(rhs, &slots, jdk, false)
            {
                continue;
            }
            let id = if b.get_stmts().is_empty() {
                b.get_id()
            } else {
                let id = BlockId(next);
                next += 1;
                new_blocks.push(JirBlock::new(
                    id,
                    b.get_source_va(),
                    vec![],
                    b.get_terminator().clone(),
                ));
                b.set_terminator(JirTerminator::Goto(id));
                id
            };
            for (h, ty) in sig {
                extra.push(JirExceptionHandler::new(id, *h, ty.clone()));
            }
        }
        method.get_blocks_mut().extend(new_blocks);
        method.get_exception_handlers_mut().extend(extra);
    }
}
