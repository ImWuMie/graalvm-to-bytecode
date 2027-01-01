use super::*;
use crate::{JirCmp, JirTerminator};

// SVM frequently compresses an intermediate reference, saves it in a
// temporary and expands it after a second TLAB allocation. Stackification
// keeps the constructor for its side effects but can discard the result.
// Give those values fresh, single-assignment destinations before matching.
// The next liveness pass drops any destinations we don't actually consume.
pub(super) fn retain_results(method: &mut JirMethod, sites: &[Site], jdk: &JdkSymbols) {
    let mut next = method
        .get_locals()
        .iter()
        .map(|l| l.get_id().0)
        .max()
        .map_or(0, |id| id + 1);
    let mut extra = Vec::new();
    let mut expected: HashMap<_, HashSet<JavaType>> = HashMap::new();
    for site in sites {
        for sig in jdk.allocation_constructors(&site.concrete) {
            for p in sig.get_params().iter().filter(|p| p.is_reference()) {
                expected
                    .entry(method.get_blocks()[site.pos.0].get_id())
                    .or_default()
                    .insert(p.clone());
            }
        }
    }
    for b in method.get_blocks_mut() {
        // A null guard is often the only remaining use of the original
        // array element after inlined path/encoding normalization. Share the
        // checked value, so the load executes once and at its original point.
        let mut term = b.get_terminator().clone();
        if let JirTerminator::CondBranch {
            lhs,
            rhs,
            cmp,
            true_target,
            false_target,
        } = &mut term
            && matches!(cmp, JirCmp::Eq | JirCmp::Ne)
            && let Some(wanted) = expected.get(if *cmp == JirCmp::Ne {
                true_target
            } else {
                false_target
            })
            && let Some(value) = (match (lhs, rhs) {
                (v, JirExpr::ConstNull) | (JirExpr::ConstNull, v) => Some(v),
                _ => None,
            })
            && matches!(value, JirExpr::LoadArray { .. } | JirExpr::LoadField { .. })
            && wanted.contains(&value.get_type())
        {
            let id = LocalId(next);
            next += 1;
            let ty = value.get_type();
            extra.push(JirLocal::new(
                id,
                format!("checked_{}", id.0),
                ty.clone(),
                false,
            ));
            let expr = std::mem::replace(value, JirExpr::Local(id, ty));
            b.get_stmts_mut().push(JirStmt::Assign { dst: id, expr });
            b.set_terminator(term);
        }
        for s in b.get_stmts_mut() {
            if let JirStmt::NewInstance {
                dst, class_name, ..
            } = s
                && dst.is_none()
            {
                let id = LocalId(next);
                next += 1;
                *dst = Some(id);
                extra.push(JirLocal::new(
                    id,
                    format!("init_{}", id.0),
                    JavaType::Object(class_name.clone()),
                    false,
                ));
            }
        }
    }
    method.get_locals_mut().extend(extra);
}

pub(super) struct Flow<'a> {
    blocks: &'a [JirBlock],
    idom: Vec<Option<usize>>,
    unique: HashSet<LocalId>,
    constructor_receivers: HashSet<LocalId>,
    types: HashMap<LocalId, &'a JavaType>,
    params: Vec<LocalId>,
}
impl<'a> Flow<'a> {
    // A constructor can be separated from its allocation by a branch which
    // computes one of its arguments. Pair only single-definition receivers
    // whose first use dominates all remaining uses, including handlers.
    pub fn deferred_constructor(&self, site: &Site) -> Option<(Location, JirStmt)> {
        if !self.unique.contains(&site.dst) || !self.constructor_receivers.contains(&site.dst) {
            return None;
        }
        let mut uses = Vec::new();
        let mut seen = HashSet::new();
        for (bi, b) in self.blocks.iter().enumerate() {
            for (i, s) in b.get_stmts().iter().enumerate() {
                seen.clear();
                s.collect_uses(&mut seen);
                if seen.contains(&site.dst) {
                    uses.push((bi, i));
                }
            }
            seen.clear();
            b.get_terminator().collect_uses(&mut seen);
            if seen.contains(&site.dst) {
                uses.push((bi, b.get_stmts().len()));
            }
        }
        let dominates = |(src, j): Location, (dst, k): Location| {
            if src == dst {
                return j <= k;
            }
            let mut cur = dst;
            while let Some(prev) = self.idom[cur] {
                if prev == cur {
                    break;
                }
                if prev == src {
                    return true;
                }
                cur = prev;
            }
            false
        };
        let &(bi, j) = uses
            .iter()
            .find(|&&p| dominates(site.pos, p) && uses.iter().all(|&u| dominates(p, u)))?;
        let JirStmt::Invoke {
            kind: crate::InvokeKind::Special,
            owner,
            name,
            desc,
            args,
            ..
        } = self.blocks[bi].get_stmts().get(j)?
        else {
            return None;
        };
        if name != "<init>"
            || owner != &site.owner
            || !matches!(args.first(),Some(JirExpr::Local(id,_)) if *id==site.dst)
            || args[1..]
                .iter()
                .any(|e| JirOptimizePass::expr_uses_local(e, site.dst))
        {
            return None;
        }
        Some((
            (bi, j),
            JirStmt::NewInstance {
                dst: Some(site.dst),
                class_name: owner.clone(),
                desc: desc.clone(),
                args: args[1..].to_vec(),
            },
        ))
    }

    pub fn new(method: &'a JirMethod) -> Self {
        let blocks = method.get_blocks();
        let n = blocks.len();
        let mut succs = vec![Vec::new(); n];
        let mut preds = vec![Vec::new(); n];
        let mut defined = HashSet::new();
        let mut constructor_receivers = HashSet::new();
        let mut multiple = HashSet::new();
        let mut params = Vec::new();
        let mut types = HashMap::new();
        for l in method.get_locals() {
            types.insert(l.get_id(), l.get_java_type());
            if l.is_param() {
                defined.insert(l.get_id());
                params.push(l.get_id());
            }
        }
        let index: HashMap<_, _> = blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.get_id(), i))
            .collect();
        for (bi, b) in blocks.iter().enumerate() {
            for id in b.get_terminator().targets() {
                if let Some(&to) = index.get(&id) {
                    succs[bi].push(to);
                    preds[to].push(bi);
                }
            }
            for stmt in b.get_stmts() {
                if let JirStmt::Invoke {
                    kind: crate::InvokeKind::Special,
                    name,
                    args,
                    ..
                } = stmt
                    && name == "<init>"
                    && let Some(JirExpr::Local(id, _)) = args.first()
                {
                    constructor_receivers.insert(*id);
                }
            }
            for id in b
                .get_stmts()
                .iter()
                .filter_map(JirStmt::defined_local)
                .chain(b.get_exception_catch_local())
            {
                if !defined.insert(id) {
                    multiple.insert(id);
                }
            }
        }
        for eh in method.get_exception_handlers() {
            if let (Some(&from), Some(&to)) = (
                index.get(&eh.get_try_block()),
                index.get(&eh.get_handler_block()),
            ) {
                succs[from].push(to);
                preds[to].push(from);
            }
        }
        defined.retain(|d| !multiple.contains(d));
        let mut idom = CfgSimplifyPass::compute_dominators(n, &succs, &preds);
        // A throw can occur before any given definition in the try block.
        for eh in method.get_exception_handlers() {
            if let Some(&to) = index.get(&eh.get_handler_block()) {
                idom[to] = None;
            }
        }
        Self {
            blocks,
            idom,
            types,
            params,
            unique: defined,
            constructor_receivers,
        }
    }

    pub fn add_values(&self, site: &Site, inputs: &mut Vec<Evidence>) {
        let (bi, i) = site.pos;
        // A captured local is already available at its field offset. Do
        // not reuse that same value as an independent argument from the CFG.
        let mut seen = HashSet::from([site.dst]);
        for e in inputs.iter() {
            if let JirExpr::Local(id, _) = e.value {
                seen.insert(id);
            }
        }
        let mut add = |id: LocalId| {
            if seen.insert(id)
                && let Some(&ty) = self.types.get(&id)
                && ty.is_reference()
            {
                inputs.push(Evidence {
                    value: JirExpr::Local(id, ty.clone()),
                    field: None,
                    available: i,
                });
            }
        };
        let mut cur = bi;
        let mut end = i;
        loop {
            let b = &self.blocks[cur];
            for stmt in b.get_stmts()[..end].iter().rev() {
                if let Some(id) = stmt.defined_local()
                    && (cur == bi || self.unique.contains(&id))
                {
                    add(id);
                }
            }
            let Some(prev) = self.idom[cur] else { break };
            if prev == cur {
                break;
            }
            cur = prev;
            end = self.blocks[cur].get_stmts().len();
        }
        for &id in &self.params {
            if self.unique.contains(&id) {
                add(id);
            }
        }
    }
}
