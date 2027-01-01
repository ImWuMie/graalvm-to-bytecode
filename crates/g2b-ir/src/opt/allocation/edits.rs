use super::*;

/// Locations are relative to the original method. Do not mutate any block
/// while its definitions or dominance information are still being queried.
#[derive(Default)]
pub(super) struct Edits {
    removed: HashSet<Location>,
    after: BTreeMap<Location, Vec<JirStmt>>,
    types: HashMap<LocalId, JavaType>,
    temporaries: Vec<JirLocal>,
    next: u32,
}

impl Edits {
    pub fn new(method: &JirMethod) -> Self {
        Self {
            next: method
                .get_locals()
                .iter()
                .map(|l| l.get_id().0)
                .max()
                .map_or(0, |i| i + 1),
            ..Self::default()
        }
    }

    pub fn set_type(&mut self, dst: LocalId, ty: JavaType) {
        self.types.insert(dst, ty);
    }

    pub fn remove_placeholder(&mut self, site: &Site) {
        self.removed.insert(site.pos);
    }

    pub fn pair(&mut self, allocation: Location, call: Location, stmt: JirStmt) {
        self.removed.insert(allocation);
        self.removed.insert(call);
        self.after.entry(call).or_default().push(stmt);
    }

    pub fn construct(
        &mut self,
        site: &Site,
        b: &JirBlock,
        fields: &[usize],
        at: usize,
        stmt: JirStmt,
    ) {
        let bi = site.pos.0;
        self.removed.insert(site.pos);
        let args = match &stmt {
            JirStmt::NewInstance { args, .. } | JirStmt::Invoke { args, .. } => args.as_slice(),
            _ => unreachable!(),
        };
        let mut consumed: Vec<_> = args.iter().collect();
        for &i in fields {
            self.removed.insert((bi, i));
            let JirStmt::StoreField { value, .. } = &b.get_stmts()[i] else {
                continue;
            };
            if let Some(idx) = consumed.iter().position(|&arg| arg == value) {
                consumed.swap_remove(idx);
            } else if !StackifyPass::is_droppable_expr(value) {
                // A constructor need not consume every back-end field. Keep
                // evaluations which can throw or have side effects in place.
                let id = LocalId(self.next);
                self.next += 1;
                self.temporaries.push(JirLocal::new(
                    id,
                    format!("init_{}", id.0),
                    value.get_type(),
                    false,
                ));
                self.after
                    .entry((bi, i))
                    .or_default()
                    .push(JirStmt::Assign {
                        dst: id,
                        expr: value.clone(),
                    });
            }
        }
        // A parent can itself be the argument of a third allocation. Carry
        // its consumers forward with it instead of reading the local too early.
        let consumers = self.after.remove(&site.pos).unwrap_or_default();
        let output = self.after.entry((bi, at)).or_default();
        output.push(stmt);
        output.extend(consumers);
    }

    pub fn apply(mut self, method: &mut JirMethod) {
        let changed: HashSet<_> = self.removed.iter().map(|p| p.0).collect();
        method.get_locals_mut().extend(self.temporaries);
        for (bi, b) in method.get_blocks_mut().iter_mut().enumerate() {
            if !changed.contains(&bi) {
                continue;
            }
            let stmts = b.get_stmts_mut();
            for (i, stmt) in std::mem::take(stmts).into_iter().enumerate() {
                if !self.removed.contains(&(bi, i)) {
                    stmts.push(stmt);
                }
                if let Some(extra) = self.after.remove(&(bi, i)) {
                    stmts.extend(extra);
                }
            }
        }
        if self.types.is_empty() {
            return;
        }
        for l in method.get_locals_mut() {
            if let Some(ty) = self.types.get(&l.get_id()) {
                *l = JirLocal::new(l.get_id(), l.get_name().into(), ty.clone(), l.is_param());
            }
        }
        for b in method.get_blocks_mut() {
            for s in b.get_stmts_mut() {
                JirOptimizePass::update_local_types_stmt(s, &self.types);
            }
            let mut t = b.get_terminator().clone();
            JirOptimizePass::update_local_types_term(&mut t, &self.types);
            b.set_terminator(t);
        }
    }
}
