//! Recognize explicit native fault paths that forward a JVM exception to its catch.
use super::*;

impl CfgSimplifyPass {
    /// A lowered checkcast sometimes constructs the failure and jumps to
    /// exactly the catch entry used by the surrounding calls. Accept only
    /// an unadorned exception creation and a transfer to that same local.
    pub(super) fn forwards_cast_failure(
        method: &JirMethod,
        fail_idx: usize,
        handler_idx: usize,
    ) -> bool {
        let blocks = method.get_blocks();
        let fail = &blocks[fail_idx];
        let handler = &blocks[handler_idx];
        let JirTerminator::Goto(dest) = fail.get_terminator() else {
            return false;
        };
        let Some(slot) = handler.get_exception_catch_local() else {
            return false;
        };
        if *dest != handler.get_id()
            && !(handler.get_stmts().is_empty()
                && handler.get_terminator() == fail.get_terminator())
        {
            return false;
        }
        let (temp, class) = match fail.get_stmts().first() {
            Some(JirStmt::Assign {
                dst,
                expr: JirExpr::NewObject(name),
            }) => (*dst, name),
            Some(JirStmt::NewInstance {
                dst: Some(dst),
                class_name,
                desc,
                args,
            }) if desc == "()V" && args.is_empty() => (*dst, class_name),
            _ => return false,
        };
        if class != "java/lang/ClassCastException" {
            return false;
        }
        match &fail.get_stmts()[1..] {
            [] => temp == slot,
            [
                JirStmt::Assign {
                    dst,
                    expr: JirExpr::Local(id, _),
                },
            ] if *id == temp && *dst == slot => {
                let live_out = crate::liveness::Liveness::for_stackification(method).live_out;
                !live_out[fail_idx].contains(&temp)
            }
            _ => false,
        }
    }

    /// Fold a single-use exception temporary back into its throw. The
    /// assignment is not observable on the exceptional edge when this block
    /// has no handler of its own.
    pub(super) fn inline_throw_temps(method: &mut JirMethod, jdk: &crate::JdkSymbols) {
        let protected = Self::build_try_signatures(method);
        for b in method.get_blocks_mut() {
            if protected.contains_key(&b.get_id()) {
                continue;
            }
            let JirTerminator::Rethrow(JirExpr::Local(id, _)) = b.get_terminator() else {
                continue;
            };
            let Some(JirStmt::Assign {
                dst,
                expr: JirExpr::NewObject(name),
            }) = b.get_stmts().last()
            else {
                continue;
            };
            if id == dst
                && jdk.is_concrete_class(name)
                && jdk.has_constructor_descriptor(name, "()V")
                && jdk.is_assignable_to(name, "java/lang/Throwable")
            {
                let exception_class = name.clone();
                b.get_stmts_mut().pop();
                b.set_terminator(JirTerminator::ThrowNew {
                    exception_class,
                    message: None,
                });
            }
        }
    }

    /// SVM can materialize a failed null guard and jump into the type
    /// dispatch used by the surrounding catch. Restore the throw only if the
    /// first applicable catch consumes exactly that object and reaches the
    /// very same continuation. An application-defined constructor is never
    /// moved under a new handler.
    pub(super) fn restore_guard_throws(method: &mut JirMethod, jdk: &crate::JdkSymbols) {
        if method.get_exception_handlers().is_empty() {
            return;
        }
        let blocks = method.get_blocks();
        let ids: HashMap<_, _> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        let sigs = Self::build_try_signatures(method);
        let incoming = Self::incoming_signatures(blocks, &sigs);
        let mut edits = Vec::new();
        let mut live = None;
        for (i, b) in blocks.iter().enumerate().skip(1) {
            if sigs.contains_key(&b.get_id()) || b.get_exception_catch_local().is_some() {
                continue;
            }
            let Some(Some(sig)) = incoming.get(&b.get_id()) else {
                continue;
            };
            if !Self::only_exception_handlers(sig, jdk) {
                continue;
            }
            let Some(JirStmt::Assign {
                dst: tmp,
                expr: JirExpr::NewObject(name),
            }) = b.get_stmts().first()
            else {
                continue;
            };
            if !Self::is_implicit_fault(name, jdk) {
                continue;
            }
            let slot = match &b.get_stmts()[1..] {
                [] => *tmp,
                [
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::Local(id, _),
                    },
                ] if id == tmp => *dst,
                _ => continue,
            };
            let Some((hid, _)) = sig
                .iter()
                .find(|(_, ty)| ty.as_ref().is_some_and(|t| jdk.is_assignable_to(name, t)))
            else {
                continue;
            };
            let Some(&hi) = ids.get(hid) else {
                continue;
            };
            let handler = &blocks[hi];
            if handler.get_exception_catch_local() != Some(slot) {
                continue;
            }
            let target = match b.get_terminator() {
                JirTerminator::Goto(dest) => *dest,
                term => {
                    let Some((class, matched, _)) = Self::match_instanceof_branch(term, *tmp)
                        .or_else(|| Self::match_instanceof_branch(term, slot))
                    else {
                        continue;
                    };
                    if !jdk.is_assignable_to(name, &class) {
                        continue;
                    }
                    matched
                }
            };
            let landing = Self::follow_empty_goto(*hid, blocks, &ids);
            let normal = Self::follow_empty_goto(target, blocks, &ids);
            let (Some(&landing_idx), Some(&normal_idx)) = (ids.get(&landing), ids.get(&normal))
            else {
                continue;
            };
            if normal != landing {
                let a = &blocks[landing_idx];
                let b = &blocks[normal_idx];
                if a.get_stmts() != b.get_stmts()
                    || a.get_terminator() != b.get_terminator()
                    || sigs.get(&landing) != sigs.get(&normal)
                {
                    continue;
                }
            }
            if slot != *tmp
                && live.get_or_insert_with(|| {
                    crate::liveness::Liveness::for_stackification(method).live_in
                })[normal_idx]
                    .contains(tmp)
            {
                continue;
            }
            edits.push((i, name.clone(), sig.to_vec()));
        }
        for (i, exception_class, sig) in edits {
            let b = &mut method.get_blocks_mut()[i];
            b.get_stmts_mut().clear();
            b.set_terminator(JirTerminator::ThrowNew {
                exception_class,
                message: None,
            });
            let id = b.get_id();
            for (h, t) in sig {
                method
                    .get_exception_handlers_mut()
                    .push(JirExceptionHandler::new(id, h, t));
            }
        }
        Self::prune_unreachable_blocks(method);
    }

    // Restricted to the VM-generated null fault, whose empty constructor
    // does not run application code. Its possible linkage/allocation errors
    // must escape these typed catch clauses.
    fn is_implicit_fault(name: &str, jdk: &crate::JdkSymbols) -> bool {
        name == "java/lang/NullPointerException"
            && jdk.is_concrete_class(name)
            && jdk.has_constructor_descriptor(name, "()V")
    }

    pub(super) fn only_exception_handlers(sig: &[CatchClause], jdk: &crate::JdkSymbols) -> bool {
        sig.iter().all(|(_, ct)| {
            ct.as_ref()
                .is_some_and(|t| jdk.is_assignable_to(t, "java/lang/Exception"))
        })
    }

    fn incoming_signatures<'a>(
        blocks: &[JirBlock],
        sigs: &'a TrySignatures,
    ) -> HashMap<BlockId, Option<&'a [CatchClause]>> {
        let mut incoming = HashMap::new();
        for b in blocks {
            let sig = sigs.get(&b.get_id()).map(Vec::as_slice);
            for succ in b.get_terminator().targets() {
                let old = incoming.entry(succ).or_insert(sig);
                if *old != sig {
                    *old = None;
                }
            }
        }
        incoming
    }

    /// A null fault cannot enter a catch for a disjoint exception type.
    /// Keep the guard inline, rather than jumping over the handler to throw.
    pub(super) fn keep_disjoint_guards(method: &mut JirMethod, jdk: &crate::JdkSymbols) {
        if method.get_exception_handlers().is_empty() {
            return;
        }
        let sigs = Self::build_try_signatures(method);
        let blocks = method.get_blocks();
        let incoming = Self::incoming_signatures(blocks, &sigs);
        let mut extra = vec![];
        for b in blocks.iter().skip(1) {
            let JirTerminator::ThrowNew {
                exception_class: name,
                message: None,
            } = b.get_terminator()
            else {
                continue;
            };
            if !b.get_stmts().is_empty()
                || sigs.contains_key(&b.get_id())
                || b.get_exception_catch_local().is_some()
            {
                continue;
            }
            let Some(Some(sig)) = incoming.get(&b.get_id()) else {
                continue;
            };
            if Self::is_implicit_fault(name, jdk)
                && Self::only_exception_handlers(sig, jdk)
                && sig
                    .iter()
                    .all(|(_, t)| t.as_ref().is_some_and(|t| !jdk.is_assignable_to(name, t)))
            {
                for (h, t) in sig.iter() {
                    extra.push(JirExceptionHandler::new(b.get_id(), *h, t.clone()));
                }
            }
        }
        method.get_exception_handlers_mut().extend(extra);
    }
}
