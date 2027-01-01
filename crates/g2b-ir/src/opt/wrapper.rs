use std::collections::HashSet;

use super::JirOptimizePass;
use crate::jir::LocalId;
use crate::{
    InvokeKind, JavaType, JdkSymbols, JirBlock, JirCmp, JirExpr, JirLocal, JirMethod, JirStmt,
    JirTerminator,
};

impl JirOptimizePass {
    // Run after copy propagation, when a captured receiver has one local ID.
    // A common example is a collection view wrapping its delegate's iterator.
    pub(crate) fn recover_wrapper_factories(method: &mut JirMethod, jdk: &JdkSymbols) {
        for index in 0..method.get_blocks().len() {
            Self::try_wrapper_factory(method, index, jdk);
        }
    }

    fn try_wrapper_factory(method: &mut JirMethod, index: usize, jdk: &JdkSymbols) -> Option<()> {
        let blocks = method.get_blocks();
        let block = &blocks[index];
        let [
            JirStmt::Assign {
                dst,
                expr: JirExpr::NewObject(wrapper),
            },
            stores @ ..,
        ] = block.get_stmts()
        else {
            return None;
        };
        let JirTerminator::Goto(next) = block.get_terminator() else {
            return None;
        };
        let (receiver, source, delegate) = Self::wrapper_capture(stores, *dst, wrapper)?;
        let factory = jdk.wrapper_factory(source, wrapper)?;
        let result = factory.get_return_type();
        let JavaType::Object(interface) = result else {
            return None;
        };
        // The inlined call first checked the receiver's private backing field.
        // A public interface has no instance fields. Keep the receiver null check.
        let guard = blocks.iter().position(|pred| {
            matches!(pred.get_terminator(),
            JirTerminator::CondBranch {
                lhs: JirExpr::LoadField { object, owner, name, .. },
                rhs: JirExpr::ConstNull, cmp: JirCmp::Eq, true_target, false_target
            } if *false_target == block.get_id() && owner == source
                && object.as_ref() == receiver && name.starts_with("f_0x")
                && blocks.iter().any(|b| b.get_id() == *true_target && b.get_stmts().is_empty()
                    && matches!(b.get_terminator(), JirTerminator::ThrowNew { exception_class, .. }
                        if exception_class == "java/lang/NullPointerException")) )
        })?;
        let load = blocks.iter().position(|b| b.get_id() == *next)?;
        Self::check_wrapper_delegate(blocks, load, *dst, wrapper, delegate, interface)?;

        // Do not rewrite allocations that escape, alias or have other uses.
        let mut uses = HashSet::new();
        let mut calls = Vec::new();
        for (i, b) in blocks.iter().enumerate() {
            b.get_terminator().collect_uses(&mut uses);
            if uses.contains(dst) || b.get_exception_catch_local() == Some(*dst) {
                return None;
            }
            if i == index || i == load {
                continue;
            }
            for (j, stmt) in b.get_stmts().iter().enumerate() {
                if stmt.defined_local() == Some(*dst) {
                    return None;
                }
                if matches!(stmt, JirStmt::Invoke { kind: InvokeKind::Interface, owner, args, .. }
                    if owner == interface && matches!(args.as_slice(), [JirExpr::Local(id, _)] if id == dst))
                {
                    calls.push((i, j));
                } else {
                    stmt.collect_uses(&mut uses);
                    if uses.contains(dst) {
                        return None;
                    }
                }
            }
        }
        if calls.is_empty() {
            return None;
        }
        let dst = *dst;
        let receiver = receiver.clone();
        let local = method
            .get_locals_mut()
            .iter_mut()
            .find(|l| l.get_id() == dst && !l.is_param())?;
        *local = JirLocal::new(dst, local.get_name().into(), result.clone(), false);
        let blocks = method.get_blocks_mut();
        let mut term = blocks[guard].get_terminator().clone();
        if let JirTerminator::CondBranch { lhs, .. } = &mut term {
            *lhs = receiver.clone();
        }
        blocks[guard].set_terminator(term);
        *blocks[index].get_stmts_mut() = vec![JirStmt::Invoke {
            dst: Some(dst),
            kind: factory.invoke_kind(),
            owner: factory.get_owner().into(),
            name: factory.get_name().into(),
            desc: factory.get_descriptor().into(),
            args: vec![receiver],
            return_type: result.clone(),
        }];
        if let JirStmt::Assign { expr, .. } = &mut blocks[load].get_stmts_mut()[0] {
            *expr = JirExpr::Local(dst, result.clone());
        }
        for (i, j) in calls {
            if let JirStmt::Invoke { args, .. } = &mut blocks[i].get_stmts_mut()[j] {
                args[0] = JirExpr::Local(dst, result.clone());
            }
        }
        Some(())
    }

    fn wrapper_capture<'a>(
        stores: &'a [JirStmt],
        dst: LocalId,
        wrapper: &str,
    ) -> Option<(&'a JirExpr, &'a str, &'a str)> {
        // Require a single capture, one unresolved delegate reference and
        // possibly zeroed primitive padding. No constructor arguments are guessed.
        let mut capture = None;
        let mut delegate = None;
        for store in stores {
            let JirStmt::StoreField {
                object: JirExpr::Local(id, _),
                owner,
                name,
                desc,
                value,
            } = store
            else {
                return None;
            };
            if *id != dst || owner != wrapper || !name.starts_with("f_0x") {
                return None;
            }
            match value {
                JirExpr::Local(id, JavaType::Object(source))
                    if *id != dst && capture.is_none() && desc.starts_with('L') =>
                {
                    capture = Some((value, source));
                }
                JirExpr::ConstLong(0) | JirExpr::ConstInt(0) | JirExpr::ConstNull
                    if desc.starts_with('L') && delegate.is_none() =>
                {
                    delegate = Some(name)
                }
                JirExpr::ConstInt(0) | JirExpr::ConstLong(0) if !desc.starts_with(['L', '[']) => {}
                _ => return None,
            }
        }
        let (receiver, source) = capture?;
        Some((receiver, source, delegate?))
    }

    fn check_wrapper_delegate(
        blocks: &[JirBlock],
        load: usize,
        dst: LocalId,
        wrapper: &str,
        delegate: &str,
        interface: &str,
    ) -> Option<()> {
        let JirStmt::Assign {
            dst: temp,
            expr:
                JirExpr::LoadField {
                    object,
                    owner,
                    name,
                    ..
                },
        } = blocks[load].get_stmts().first()?
        else {
            return None;
        };
        if owner != wrapper
            || name != delegate
            || *temp == dst
            || !matches!(object.as_ref(), JirExpr::Local(id, _) if *id == dst)
        {
            return None;
        }
        // Confirm the delegate type from the explicit null and instanceof checks.
        let JirTerminator::CondBranch {
            lhs: JirExpr::Local(checked, _),
            rhs: JirExpr::ConstNull,
            cmp: JirCmp::Eq,
            false_target,
            ..
        } = blocks[load].get_terminator()
        else {
            return None;
        };
        let check = blocks.iter().find(|b| b.get_id() == *false_target)?;
        if checked != temp
            || blocks[load].get_stmts().len() != 1
            || !check.get_stmts().is_empty()
            || !matches!(check.get_terminator(), JirTerminator::CondBranch {
                lhs: JirExpr::InstanceOf { expr, class_name }, ..
            } if class_name == interface && matches!(expr.as_ref(), JirExpr::Local(id, _) if id == temp))
        {
            return None;
        }
        Some(())
    }
}
