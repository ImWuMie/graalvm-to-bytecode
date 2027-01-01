use super::*;

// A call pushes the return address before the callee reserves its frame.
// Offsets are measured from the caller's stack pointer, not parameter indices.
const WORD: i64 = 8;

pub(super) fn incoming_loads(cfg: &MachineCfg, abi: &dyn TargetAbi) -> HashMap<u64, i64> {
    let mut loads = HashMap::new();
    let frame = cfg.get_frame_alloc_bytes();
    if frame <= 0 {
        return loads;
    }
    let mut overwritten = Vec::new();
    let sp = abi.get_stack_pointer_register();
    for ins in cfg.get_blocks().iter().flat_map(|b| &b.instructions) {
        match ins.get_operands() {
            [Operand::Reg { width_bits: 64, .. }, Operand::Mem(m)]
                if ins.get_op() == OpKind::Mov
                    && m.get_base() == Some(sp)
                    && m.get_index().is_none()
                    && m.get_size_bytes() == 8 =>
            {
                let Some(slot) = m
                    .get_displacement()
                    .checked_sub(frame)
                    .and_then(|d| d.checked_sub(WORD))
                else {
                    continue;
                };
                if slot >= WORD && slot % WORD == 0 {
                    loads.insert(ins.get_address(), slot);
                }
            }
            [Operand::Mem(m), ..]
                if m.get_base() == Some(sp)
                    && m.get_displacement() > frame
                    && !matches!(ins.get_op(), OpKind::Cmp | OpKind::Test) =>
            {
                let disp = m.get_displacement() - frame - WORD;
                overwritten.push(disp..disp.saturating_add(i64::from(m.get_size_bytes())));
            }
            _ => {}
        }
    }
    loads.retain(|_, slot| {
        !overwritten
            .iter()
            .any(|r| *slot < r.end && r.start < *slot + WORD)
    });
    loads
}

#[derive(Default)]
pub(in crate::lifter) struct StackArguments {
    pub(in crate::lifter) output_stores: HashMap<u64, String>,
    pub(in crate::lifter) pending_fields: HashSet<(String, usize)>,
    candidates: HashMap<u64, BTreeMap<i64, Option<String>>>,
    slots: HashMap<u64, BTreeMap<usize, i64>>,
    nulls: HashSet<(u64, i64)>,
}

impl StackArguments {
    pub(in crate::lifter) fn observe(&mut self, uses: &[ReceiverUse]) {
        for usage in uses {
            let Origin::Argument(slot) = usage.origin else {
                continue;
            };
            self.candidates
                .entry(usage.method)
                .or_default()
                .entry(slot)
                .and_modify(|ty| {
                    if ty.as_ref() != Some(&usage.receiver) {
                        *ty = None;
                    }
                })
                .or_insert_with(|| Some(usage.receiver.clone()));
        }
    }

    // Only add proven parameters to a direct method. Every call site must
    // supply the same full-width slot. An explicit heap-base value represents
    // a real null and must survive even if another caller supplies a stream.
    // A reference still typed as Object is compatible but cannot establish
    // the type on its own.
    pub(in crate::lifter) fn extend(
        &mut self,
        callee: u64,
        callers: &HashSet<u64>,
        cfgs: &HashMap<u64, MachineCfg>,
        abi: &dyn TargetAbi,
        params: &mut Vec<JavaType>,
    ) -> bool {
        let Some(candidates) = self.candidates.get_mut(&callee) else {
            return false;
        };
        let mut changed = false;
        for (&slot, ty) in candidates.iter() {
            let Some(ty) = ty else { continue };
            let mut nulls = Vec::new();
            let mut has_exact_type = false;
            let Some(stores) = call_stores(callee, slot, callers, cfgs, abi) else {
                continue;
            };
            if !stores.into_iter().all(|store| {
                if store.reg == abi.get_heap_base_register() {
                    nulls.push((store.call, slot));
                    return true;
                }
                let Some(class) = self.output_stores.get(&store.address) else {
                    return false;
                };
                has_exact_type |= class == ty;
                class == ty || class == "java/lang/Object"
            }) || !has_exact_type
            {
                continue;
            }
            self.slots
                .entry(callee)
                .or_default()
                .insert(params.len(), slot);
            self.nulls.extend(nulls);
            params.push(JavaType::Object(ty.clone()));
            changed = true;
        }
        if changed {
            for slot in self.slots[&callee].values() {
                candidates.remove(slot);
            }
        }
        changed
    }

    pub(in crate::lifter) fn incoming(
        &self,
        method: u64,
        frame: i64,
        index: usize,
    ) -> Option<MachineLoc> {
        let slot = *self.slots.get(&method)?.get(&index)?;
        Some(MachineLoc::Stack(frame + WORD + slot))
    }

    pub(in crate::lifter) fn outgoing(
        &self,
        callee: u64,
        call: u64,
        index: usize,
    ) -> Option<Option<MachineLoc>> {
        let slot = *self.slots.get(&callee)?.get(&index)?;
        Some((!self.nulls.contains(&(call, slot))).then_some(MachineLoc::Stack(slot)))
    }
}

fn outgoing_store(
    before: &[DecodedInstruction],
    slot: i64,
    abi: &dyn TargetAbi,
) -> Option<(u64, RegId)> {
    for ins in before.iter().rev() {
        if ins.get_op() == OpKind::Call {
            break;
        }
        if let [Operand::Mem(m), ..] = ins.get_operands()
            && m.get_base() == Some(abi.get_stack_pointer_register())
            && !matches!(ins.get_op(), OpKind::Cmp | OpKind::Test)
        {
            let offset = m.get_displacement();
            if m.get_index().is_some() {
                return None;
            }
            if offset >= slot + WORD || offset.saturating_add(i64::from(m.get_size_bytes())) <= slot
            {
                continue;
            }
            return match ins.get_operands() {
                [
                    _,
                    Operand::Reg {
                        reg,
                        width_bits: 64,
                    },
                ] if ins.get_op() == OpKind::Mov && offset == slot && m.get_size_bytes() == 8 => {
                    Some((ins.get_address(), *reg))
                }
                _ => None,
            };
        }
    }
    None
}

struct Store {
    caller: u64,
    call: u64,
    address: u64,
    reg: RegId,
}

pub(in crate::lifter) struct DirectCalls<'a> {
    pub(in crate::lifter) cfgs: &'a HashMap<u64, MachineCfg>,
    pub(in crate::lifter) abi: &'a dyn TargetAbi,
    pub(in crate::lifter) callers: &'a HashMap<u64, HashSet<u64>>,
    pub(in crate::lifter) methods: &'a HashMap<u64, (&'a CompiledMethod, String, String)>,
    pub(in crate::lifter) vtable: &'a HashSet<u64>,
    pub(in crate::lifter) unmodifiable: &'a HashSet<u64>,
    pub(in crate::lifter) skeleton: &'a FieldSkeleton,
}

impl DirectCalls<'_> {
    fn incoming(&self, method: u64, slot: i64) -> Option<Vec<Store>> {
        let (compiled, _, name) = self.methods.get(&method)?;
        if self.vtable.contains(&method)
            || self.unmodifiable.contains(&method)
            || compiled.is_entry_point()
            || name == "<clinit>"
            || !self.cfgs.contains_key(&method)
        {
            return None;
        }
        call_stores(
            method,
            slot,
            self.callers.get(&method)?,
            self.cfgs,
            self.abi,
        )
    }

    fn source(&self, store: &Store, sigs: &HashMap<u64, MethodSignature>) -> Option<Origin> {
        let cfg = self.cfgs.get(&store.caller)?;
        let loads = incoming_loads(cfg, self.abi);
        let instance = !sigs.get(&store.caller)?.is_static();
        Trace::default()
            .trace(cfg, self.abi, &loads, instance, |addr, path| {
                if addr != store.address {
                    return None;
                }
                let source = path.sources.get(&MachineLoc::Reg(store.reg))?;
                source.decoded.then_some(source.origin)
            })
            .into_iter()
            .next()
    }
}

impl StackArguments {
    // A caller may pass a writer extracted from an incoming context. Follow
    // that context through direct forwarders until a typed field proves the
    // receiver's declaring class. No signature changes until the whole chain
    // can be represented, including the input at every caller.
    pub(in crate::lifter) fn resolve_forwarded(
        &mut self,
        calls: &DirectCalls<'_>,
        sigs: &mut HashMap<u64, MethodSignature>,
        relift: &mut HashSet<u64>,
    ) {
        self.pending_fields.clear();
        let targets: BTreeMap<_, _> = self
            .candidates
            .iter()
            .map(|(&va, slots)| (va, slots.clone()))
            .collect();
        for (target, slots) in targets {
            if !sigs.contains_key(&target) {
                continue;
            }
            for (slot, ty) in slots {
                let Some(ty) = ty else { continue };
                let Some(chain) = self.forwarded_chain(calls, sigs, target, slot, &ty) else {
                    continue;
                };
                if chain.iter().any(|(&method, (slot, _))| {
                    self.slots
                        .get(&method)
                        .is_some_and(|slots| slots.values().any(|s| s == slot))
                }) {
                    continue;
                }
                for (method, (off, name)) in chain {
                    let sig = &sigs[&method];
                    let mut params = sig.get_params().to_vec();
                    self.slots
                        .entry(method)
                        .or_default()
                        .insert(params.len(), off);
                    params.push(JavaType::Object(name));
                    sigs.insert(
                        method,
                        MethodSignature::new(
                            params,
                            sig.get_return_type().clone(),
                            sig.is_static(),
                        ),
                    );
                    relift.insert(method);
                    relift.extend(&calls.callers[&method]);
                }
                self.candidates.get_mut(&target).unwrap().remove(&slot);
            }
        }
    }

    fn reference_field<'a>(
        &mut self,
        skeleton: &'a FieldSkeleton,
        owner: &str,
        offset: usize,
    ) -> Option<&'a str> {
        if skeleton.is_known_reference_offset(owner, offset) != Some(true)
            || skeleton.is_monitor_offset(owner, offset)
        {
            return None;
        }
        match skeleton.get_seeded_ref_field(owner, offset) {
            Some(JavaType::Object(name)) => Some(name),
            Some(_) => None,
            None => {
                let canonical = skeleton.resolve_canonical_ref_owner(owner, offset);
                self.pending_fields.insert((canonical, offset));
                None
            }
        }
    }

    fn forwarded_chain(
        &mut self,
        calls: &DirectCalls<'_>,
        sigs: &HashMap<u64, MethodSignature>,
        target: u64,
        slot: i64,
        ty: &str,
    ) -> Option<BTreeMap<u64, (i64, String)>> {
        let mut work = VecDeque::new();
        let mut forwarding = BTreeMap::new();
        for store in calls.incoming(target, slot)? {
            let Origin::Member {
                slot: Some(arg),
                offset,
            } = calls.source(&store, sigs)?
            else {
                return None;
            };
            work.push_back((store.caller, arg, offset));
        }
        let mut owner = None;
        while let Some((method, arg, offset)) = work.pop_front() {
            if method == target || !sigs.contains_key(&method) {
                return None;
            }
            if let Some(prev) = forwarding.insert(method, (arg, offset)) {
                if prev != (arg, offset) {
                    return None;
                }
                continue;
            }
            for store in calls.incoming(method, arg)? {
                match calls.source(&store, sigs) {
                    Some(Origin::Argument(upstream)) => {
                        work.push_back((store.caller, upstream, offset))
                    }
                    Some(Origin::Member {
                        slot: None,
                        offset: field,
                    }) => {
                        let (_, caller, _) = calls.methods.get(&store.caller)?;
                        let skel = calls.skeleton;
                        let name = self.reference_field(skel, caller, field)?;
                        let class = skel.resolve_canonical_ref_owner(name, offset);
                        if self.reference_field(skel, &class, offset)? != ty
                            || owner.as_ref().is_some_and(|prev| prev != &class)
                        {
                            return None;
                        }
                        owner = Some(class);
                    }
                    None if self
                        .output_stores
                        .get(&store.address)
                        .is_some_and(|c| c == "java/lang/Object") => {}
                    _ => return None,
                }
            }
        }
        let owner = owner?;
        let mut plan = BTreeMap::from([(target, (slot, ty.to_owned()))]);
        for (method, (arg, _)) in forwarding {
            plan.insert(method, (arg, owner.clone()));
        }
        Some(plan)
    }
}

fn call_stores(
    callee: u64,
    slot: i64,
    callers: &HashSet<u64>,
    cfgs: &HashMap<u64, MachineCfg>,
    abi: &dyn TargetAbi,
) -> Option<Vec<Store>> {
    let mut out = Vec::new();
    for &caller in callers {
        let cfg = cfgs.get(&caller)?;
        let start = out.len();
        for block in cfg.get_blocks() {
            for (i, ins) in block.instructions.iter().enumerate() {
                if ins.get_op() != OpKind::Call
                    || ins.get_operands() != [Operand::BranchTarget(callee)]
                {
                    continue;
                }
                // An exception range often isolates a call in its own block.
                let before = if i == 0 {
                    let mut preds = cfg.get_blocks().iter().filter(|b| {
                        b.successors.contains(&block.id) || b.exception_targets.contains(&block.id)
                    });
                    let prev = preds.next()?;
                    if preds.next().is_some()
                        || prev.successors != [block.id]
                        || prev.tlab_alloc.is_some()
                        || prev.id == block.id
                    {
                        return None;
                    }
                    &prev.instructions[..]
                } else {
                    &block.instructions[..i]
                };
                let (address, reg) = outgoing_store(before, slot, abi)?;
                out.push(Store {
                    caller,
                    call: ins.get_address(),
                    address,
                    reg,
                });
            }
        }
        if out.len() == start {
            return None;
        }
    }
    Some(out)
}
