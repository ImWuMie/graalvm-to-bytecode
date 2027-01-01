//! Recover the origins of output receivers through spills and branch joins.
//! Object fields require decompression and a null test. Stack parameters
//! require a matching outgoing slot at every direct caller.

use super::*;

mod stack;
#[cfg(test)]
mod tests;
pub(super) use stack::{DirectCalls, StackArguments};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct FieldLoad {
    address: u64,
    offset: usize,
    base: RegId,
}

impl FieldLoad {
    pub(super) fn from_object(
        address: u64,
        mem: &MemOperand,
        state: &AbstractState,
    ) -> Option<Self> {
        let base = mem.get_base()?;
        let offset = usize::try_from(mem.get_displacement()).ok()?;
        (mem.get_index().is_none()
            && mem.get_size_bytes() == 4
            && offset > 0
            && offset.is_multiple_of(4)
            && matches!(state.get(&MachineLoc::Reg(base)),
                Some(AbstractVal::Ref(JavaType::Object(name))) if name == "java/lang/Object"))
        .then_some(Self {
            address,
            offset,
            base,
        })
    }
}

pub(super) struct ReceiverUse {
    pub(super) method: u64,
    origin: Origin,
    pub(super) receiver: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Origin {
    Field(FieldLoad),
    Argument(i64),
    This,
    Member { slot: Option<i64>, offset: usize },
}

#[derive(Default)]
pub(super) struct Trace {
    pub(super) loads: HashMap<u64, FieldLoad>,
    pub(super) calls: HashMap<u64, String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Source {
    origin: Origin,
    decoded: bool,
}

impl Source {
    fn width(self) -> i64 {
        if self.decoded { 8 } else { 4 }
    }
}

#[derive(Clone, Default)]
struct Path {
    sources: HashMap<MachineLoc, Source>,
    tested: HashSet<FieldLoad>,
}

impl Trace {
    // A join retains a source and its guard only when all paths agree. Keep
    // observations per block until the incoming states reach a fixed point.
    pub(super) fn collect(
        &self,
        cfg: &MachineCfg,
        abi: &dyn TargetAbi,
        method: u64,
        uses: &mut Vec<ReceiverUse>,
    ) {
        let blocks = cfg.get_blocks();
        if self.calls.is_empty() || blocks.is_empty() {
            return;
        }
        let stack_loads = stack::incoming_loads(cfg, abi);
        if self.loads.is_empty() && stack_loads.is_empty() {
            return;
        }
        let recv = MachineLoc::Reg(abi.get_java_int_param_registers()[0]);
        uses.extend(self.trace(cfg, abi, &stack_loads, false, |addr, path| {
            let owner = self.calls.get(&addr)?;
            let source = path.sources.get(&recv)?;
            if source.decoded
                && match source.origin {
                    Origin::Field(load) => path.tested.contains(&load),
                    Origin::Argument(_) => true,
                    _ => false,
                }
            {
                Some(ReceiverUse {
                    method,
                    origin: source.origin,
                    receiver: owner.clone(),
                })
            } else {
                None
            }
        }));
    }

    fn trace<T>(
        &self,
        cfg: &MachineCfg,
        abi: &dyn TargetAbi,
        stack_loads: &HashMap<u64, i64>,
        track_this: bool,
        observe: impl Fn(u64, &Path) -> Option<T>,
    ) -> Vec<T> {
        let blocks = cfg.get_blocks();
        if blocks.is_empty() {
            return Vec::new();
        }
        let mut inputs = vec![None; blocks.len()];
        let mut observed: Vec<Vec<T>> = (0..blocks.len()).map(|_| vec![]).collect();
        let mut work = VecDeque::new();
        let handlers = blocks
            .iter()
            .flat_map(|b| b.exception_targets.iter().copied());
        for entry in std::iter::once(0).chain(handlers) {
            if inputs[entry].is_none() {
                inputs[entry] = Some(Path::default());
                work.push_back(entry);
            }
        }
        if track_this && let Some(path) = &mut inputs[0] {
            path.sources.insert(
                MachineLoc::Reg(abi.get_java_int_param_registers()[0]),
                Source {
                    origin: Origin::This,
                    decoded: true,
                },
            );
        }
        while let Some(bid) = work.pop_front() {
            let b = &blocks[bid];
            let mut path = inputs[bid].clone().unwrap_or_default();
            observed[bid].clear();
            for (i, ins) in b.instructions.iter().enumerate() {
                let addr = ins.get_address();
                if let Some(value) = observe(addr, &path) {
                    observed[bid].push(value);
                }
                let next = b.instructions.get(i + 1).map(DecodedInstruction::get_op);
                let origin = self
                    .loads
                    .get(&addr)
                    .copied()
                    .map(Origin::Field)
                    .or_else(|| stack_loads.get(&addr).copied().map(Origin::Argument));
                path.step(ins, next, abi, origin);
            }
            if let Some(alloc) = &b.tlab_alloc {
                path.clear_registers();
                for &(offset, ..) in &alloc.extra_spills {
                    path.overwrite_stack(offset, 8);
                }
                for ins in alloc.pre_instrs.iter().chain(&alloc.post_instrs) {
                    if let [Operand::Mem(m), ..] = ins.get_operands()
                        && m.get_base() == Some(abi.get_stack_pointer_register())
                    {
                        path.overwrite_stack(m.get_displacement(), i64::from(m.get_size_bytes()));
                    }
                }
            }
            path.tested
                .retain(|t| path.sources.values().any(|s| s.origin == Origin::Field(*t)));
            for &succ in &b.successors {
                if let Some(prev) = &mut inputs[succ] {
                    let count = prev.sources.len() + prev.tested.len();
                    prev.sources.retain(|k, v| path.sources.get(k) == Some(v));
                    prev.tested.retain(|t| path.tested.contains(t));
                    if count == prev.sources.len() + prev.tested.len() {
                        continue;
                    }
                } else {
                    inputs[succ] = Some(path.clone());
                }
                work.push_back(succ);
            }
        }
        observed.into_iter().flatten().collect()
    }
}

impl Path {
    fn clear_registers(&mut self) {
        self.sources
            .retain(|l, _| matches!(l, MachineLoc::Stack(_)));
    }

    fn overwrite_stack(&mut self, start: i64, width: i64) {
        let end = start.saturating_add(width);
        self.sources.retain(|loc, source| match *loc {
            MachineLoc::Stack(off) => off >= end || off.saturating_add(source.width()) <= start,
            MachineLoc::Reg(_) => true,
        });
    }

    fn step(
        &mut self,
        ins: &DecodedInstruction,
        next: Option<OpKind>,
        abi: &dyn TargetAbi,
        origin: Option<Origin>,
    ) {
        let op = ins.get_op();
        let operands = ins.get_operands();
        if let Some(Origin::Field(load)) = origin {
            self.tested.remove(&load);
        }
        let stack = abi.get_stack_pointer_register();
        let location = |operand: &Operand| match operand {
            Operand::Reg { reg, .. } => Some(MachineLoc::Reg(*reg)),
            Operand::Mem(m) if m.get_base() == Some(stack) && m.get_index().is_none() => {
                Some(MachineLoc::Stack(m.get_displacement()))
            }
            _ => None,
        };
        let width = |operand: &Operand| match operand {
            Operand::Reg { width_bits, .. } => i64::from(*width_bits / 8),
            Operand::Mem(m) => i64::from(m.get_size_bytes()),
            _ => 0,
        };
        match op {
            OpKind::Call => return self.clear_registers(),
            OpKind::Test | OpKind::Cmp => {
                if let [a, b] = operands
                    && matches!(
                        next,
                        Some(OpKind::Jcc(ConditionCode::Eq | ConditionCode::Ne))
                    )
                    && ((op == OpKind::Test && a == b)
                        || (op == OpKind::Cmp && *b == Operand::Imm(0)))
                    && let Some(src) = location(a).and_then(|l| self.sources.get(&l))
                    && width(a) == src.width()
                    && let Origin::Field(load) = src.origin
                {
                    self.tested.insert(load);
                }
                return;
            }
            OpKind::Jcc(_) | OpKind::Jmp | OpKind::Nop => return,
            OpKind::Xchg if matches!(operands, [a, b] if a == b) => return,
            OpKind::CmpXchg | OpKind::XAdd | OpKind::Xchg => {
                // A monitor operation can clobber an accumulator and its
                // memory operand, but it leaves unrelated spills intact.
                let count = if op == OpKind::CmpXchg {
                    self.sources.remove(&MachineLoc::Reg(RegId::Rax));
                    1
                } else {
                    2
                };
                for dst in operands.iter().take(count) {
                    match location(dst) {
                        Some(MachineLoc::Reg(r)) if r == stack => self.sources.clear(),
                        Some(MachineLoc::Reg(r)) => {
                            self.sources.remove(&MachineLoc::Reg(r));
                        }
                        Some(MachineLoc::Stack(off)) => self.overwrite_stack(off, width(dst)),
                        None if matches!(dst, Operand::Mem(m) if m.get_base() == Some(stack)) => {
                            self.sources.clear()
                        }
                        _ => {}
                    }
                }
                return;
            }
            OpKind::Mul | OpKind::Div | OpKind::IDiv | OpKind::Cdq | OpKind::Cqo => {
                self.sources.remove(&MachineLoc::Reg(RegId::Rax));
                self.sources.remove(&MachineLoc::Reg(RegId::Rdx));
                return;
            }
            OpKind::Unknown | OpKind::Push | OpKind::Pop | OpKind::RepMovsb | OpKind::RepStosb => {
                return self.sources.clear();
            }
            _ => {}
        }
        let Some(dst) = operands.first().and_then(location) else {
            return;
        };
        let src = match (op, operands) {
            (OpKind::Mov, [_, Operand::Mem(m)])
                if m.get_size_bytes() == 4
                    && m.get_index().is_none()
                    && m.get_base() != Some(stack)
                    && m.get_displacement() > 0
                    && origin.is_none()
                    && width(&operands[0]) == 4 =>
            {
                m.get_base()
                    .and_then(|base| self.sources.get(&MachineLoc::Reg(base)))
                    .filter(|s| s.decoded)
                    .and_then(|s| {
                        let slot = match s.origin {
                            Origin::Argument(slot) => Some(slot),
                            Origin::This => None,
                            _ => return None,
                        };
                        Some(Source {
                            origin: Origin::Member {
                                slot,
                                offset: m.get_displacement() as usize,
                            },
                            decoded: false,
                        })
                    })
            }
            (OpKind::Mov, [_, from]) => origin
                .map(|origin| Source {
                    origin,
                    decoded: matches!(origin, Origin::Argument(_)),
                })
                .or_else(|| location(from).and_then(|l| self.sources.get(&l).copied()))
                .filter(|s| width(from) == s.width() && width(&operands[0]) == s.width()),
            (OpKind::Lea, [_, Operand::Mem(mem)])
                if mem.get_base() == Some(abi.get_heap_base_register())
                    && mem.get_scale() == 8
                    && width(&operands[0]) == 8
                    && mem.get_displacement() == 0 =>
            {
                mem.get_index()
                    .and_then(|r| self.sources.get(&MachineLoc::Reg(r)))
                    .filter(|s| !s.decoded)
                    .map(|s| Source {
                        decoded: true,
                        ..*s
                    })
            }
            _ => None,
        };
        match dst {
            MachineLoc::Stack(off) => self.overwrite_stack(off, width(&operands[0])),
            MachineLoc::Reg(r) if r == stack => {
                self.sources
                    .retain(|loc, _| matches!(loc, MachineLoc::Reg(reg) if *reg!=stack));
                return;
            }
            MachineLoc::Reg(_) => {
                self.sources.remove(&dst);
            }
        }
        if let Some(src) = src {
            self.sources.insert(dst, src);
        }
    }
}

pub(super) struct ReceiverField {
    owner: String,
    name: String,
    pub(super) ty: JavaType,
}

impl ReceiverField {
    pub(super) fn read(
        &self,
        source: FieldLoad,
        state: &AbstractState,
        pool: &mut LocalPool,
    ) -> JirExpr {
        let object = MethodLifter::read_loc_with_type(
            MachineLoc::Reg(source.base),
            &JavaType::Object("java/lang/Object".into()),
            state,
            pool,
        );
        JirExpr::LoadField {
            object: Box::new(object),
            owner: self.owner.clone(),
            name: self.name.clone(),
            desc: self.ty.get_descriptor(),
            java_type: self.ty.clone(),
        }
    }
}

pub(super) fn resolve(
    uses: &[ReceiverUse],
    fields: &HashMap<(String, usize), (String, JavaType)>,
    skeleton: &FieldSkeleton,
    result: &mut HashMap<FieldLoad, ReceiverField>,
) -> HashSet<u64> {
    // Index only fields established independently by the first field pass.
    // Multiple owners at the same offset with the same type are ambiguous.
    let mut by_type = HashMap::new();
    for ((owner, offset), (name, ty)) in fields {
        if let JavaType::Object(class) = ty
            && skeleton.is_known_reference_offset(owner, *offset) == Some(true)
            && !skeleton.is_monitor_offset(owner, *offset)
        {
            by_type
                .entry((*offset, class.as_str()))
                .and_modify(|candidate| *candidate = None)
                .or_insert(Some((owner, name, ty)));
        }
    }
    let mut receivers = HashMap::new();
    for usage in uses {
        let Origin::Field(load) = usage.origin else {
            continue;
        };
        receivers
            .entry(load)
            .and_modify(|prev: &mut Option<&ReceiverUse>| {
                if prev.is_some_and(|p| p.receiver != usage.receiver) {
                    *prev = None;
                }
            })
            .or_insert(Some(usage));
    }
    let mut relift = HashSet::new();
    for (load, usage) in receivers {
        let Some(usage) = usage else { continue };
        let key = (load.offset, usage.receiver.as_str());
        if let Some(&Some((owner, name, ty))) = by_type.get(&key) {
            relift.insert(usage.method);
            result.insert(
                load,
                ReceiverField {
                    owner: owner.clone(),
                    name: name.clone(),
                    ty: ty.clone(),
                },
            );
        }
    }
    relift
}
