use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use g2b_arch::{ConditionCode, DecodedInstruction, OpKind, Operand, RegId};
use g2b_binary::BinaryImage;
use g2b_svm::{CompiledMethod, SvmMetadata};

use crate::types::JavaType;

mod split_alloc;

#[derive(Debug, Clone)]
pub struct JumpTableInfo {
    pub table_instr_start_va: u64,
    pub jmp_va: u64,
    pub index_reg: RegId,
    pub low: i32,
    pub high: i32,
    pub target_vas: Vec<u64>,
    pub default_va: u64,
}

#[derive(Debug, Clone)]
pub struct ExtraTlabAlloc {
    pub dst_reg: RegId,
    pub offset_in_primary: i64,
    pub hub_name: String,
    pub java_type: JavaType,
    pub is_array: bool,
    pub length_imm: Option<i32>,
    pub length_reg: Option<RegId>,
    pub post_idx: usize,
}

#[derive(Debug, Clone)]
pub struct TlabAllocInfo {
    pub entry_va: u64,
    pub continue_va: u64,
    pub dst_reg: RegId,
    pub length_reg: Option<RegId>,
    pub length_imm: Option<i32>,
    pub hub_name: String,
    pub java_type: JavaType,
    pub is_array: bool,
    pub extra_allocs: Vec<ExtraTlabAlloc>,
    pub extra_spills: Vec<(i64, RegId, JavaType)>,
    pub pre_instrs: Vec<DecodedInstruction>,
    pub post_instrs: Vec<DecodedInstruction>,
    pub clobbered_regs: Vec<RegId>,
}

#[derive(Debug, Clone)]
pub struct MachineBlock {
    pub id: usize,
    pub start_va: u64,
    pub instructions: Vec<DecodedInstruction>,
    pub successors: Vec<usize>,
    pub exception_targets: Vec<usize>,
    pub tlab_alloc: Option<TlabAllocInfo>,
    pub jump_table: Option<JumpTableInfo>,
    pub write_barrier_cut: Option<usize>,
}

pub struct MachineCfg {
    blocks: Vec<MachineBlock>,
    va_to_block: HashMap<u64, usize>,
    frame_alloc_bytes: i64,
}

impl MachineCfg {
    pub fn from_blocks(mut blocks: Vec<MachineBlock>, frame_alloc_bytes: i64) -> Self {
        let mut va_to_block = HashMap::with_capacity(blocks.len());
        for block in &mut blocks {
            va_to_block.insert(block.start_va, block.id);
            // For an ordinary instance the apparent array length is its first
            // field. It must not introduce a phantom factory argument.
            if let Some(alloc) = &mut block.tlab_alloc
                && !alloc.is_array
            {
                alloc.length_reg = None;
                alloc.length_imm = None;
            }
        }
        Self {
            blocks,
            va_to_block,
            frame_alloc_bytes,
        }
    }

    pub fn build(
        method: &CompiledMethod,
        raw_instrs: &[DecodedInstruction],
        meta: &SvmMetadata,
        image: &dyn BinaryImage,
    ) -> Self {
        let start_va = method.get_start_va();
        let end_va = method.get_end_va();

        let (jump_tables, min_table_va) =
            Self::detect_jump_tables(raw_instrs, image, start_va, end_va);

        let trimmed_end = raw_instrs
            .iter()
            .take_while(|ins| min_table_va.is_none_or(|tva| ins.get_address() < tva))
            .collect::<Vec<_>>()
            .iter()
            .rposition(|ins| ins.get_op() != OpKind::Trap)
            .map(|i| i + 1)
            .unwrap_or(0);
        let instrs = &raw_instrs[..trimmed_end];

        let mut frame_alloc_bytes = 0i64;
        if let Some(first) = instrs.first() {
            if first.get_op() == OpKind::Lea {
                if let [Operand::Reg { .. }, Operand::Mem(m)] = first.get_operands()
                    && m.get_base() == Some(RegId::Rsp)
                    && m.get_displacement() < 0
                {
                    frame_alloc_bytes = -m.get_displacement();
                }
            } else if first.get_op() == OpKind::Sub
                && let [
                    Operand::Reg {
                        reg: RegId::Rsp, ..
                    },
                    Operand::Imm(n),
                ] = first.get_operands()
            {
                frame_alloc_bytes = *n;
            }
        }

        let tlab_allocs = Self::detect_tlab_allocations(instrs, meta);

        let mut call_ex_map: HashMap<u64, u64> = HashMap::new();
        for sp in method.get_safepoints() {
            if let Some(ex_va) = sp.get_exception_handler_va()
                && ex_va >= start_va
                && ex_va < end_va
            {
                call_ex_map.insert(sp.get_va(), ex_va);
            }
        }

        let mut leaders = BTreeSet::new();
        if let Some(first) = instrs.first() {
            leaders.insert(first.get_address());
        }
        for alloc in &tlab_allocs {
            leaders.insert(alloc.entry_va);
            leaders.insert(alloc.continue_va);
        }
        for jt in &jump_tables {
            leaders.insert(jt.table_instr_start_va);
            if jt.default_va >= start_va && jt.default_va < end_va {
                leaders.insert(jt.default_va);
            }
            for &tva in &jt.target_vas {
                if tva >= start_va && tva < end_va {
                    leaders.insert(tva);
                }
            }
        }
        for (&sp_va, &ex_va) in &call_ex_map {
            leaders.insert(ex_va);
            if sp_va >= start_va && sp_va < end_va {
                leaders.insert(sp_va);
            }
        }

        for ins in instrs {
            match ins.get_op() {
                OpKind::Jmp | OpKind::Jcc(_) => {
                    if let Some(Operand::BranchTarget(target)) = ins.get_operands().first()
                        && *target >= start_va
                        && *target < end_va
                    {
                        leaders.insert(*target);
                    }
                    let next = ins.get_next_address();
                    if next < end_va {
                        leaders.insert(next);
                    }
                }
                OpKind::Ret | OpKind::Trap => {
                    let next = ins.get_next_address();
                    if next < end_va {
                        leaders.insert(next);
                    }
                }
                OpKind::Call => {
                    let next = ins.get_next_address();
                    if Self::is_noreturn_call(ins, meta) && next < end_va {
                        leaders.insert(next);
                    }
                    if call_ex_map.contains_key(&next) {
                        leaders.insert(ins.get_address());
                        if next < end_va {
                            leaders.insert(next);
                        }
                    }
                }
                _ => {}
            }
        }

        let mut blocks = Vec::new();
        let mut va_to_block = HashMap::new();
        let mut current: Vec<DecodedInstruction> = Vec::new();
        let mut cur_start = 0u64;

        for ins in instrs {
            let va = ins.get_address();
            if leaders.contains(&va) && !current.is_empty() {
                let id = blocks.len();
                va_to_block.insert(cur_start, id);
                blocks.push(MachineBlock {
                    id,
                    start_va: cur_start,
                    instructions: std::mem::take(&mut current),
                    successors: Vec::new(),
                    exception_targets: Vec::new(),
                    tlab_alloc: None,
                    jump_table: None,
                    write_barrier_cut: None,
                });
            }
            if current.is_empty() {
                cur_start = va;
            }
            current.push(ins.clone());
        }
        if !current.is_empty() {
            let id = blocks.len();
            va_to_block.insert(cur_start, id);
            blocks.push(MachineBlock {
                id,
                start_va: cur_start,
                instructions: current,
                successors: Vec::new(),
                exception_targets: Vec::new(),
                tlab_alloc: None,
                jump_table: None,
                write_barrier_cut: None,
            });
        }

        for alloc in tlab_allocs {
            if let Some(&bid) = va_to_block.get(&alloc.entry_va) {
                blocks[bid].tlab_alloc = Some(alloc);
            }
        }
        for jt in jump_tables {
            if let Some(&bid) = va_to_block.get(&jt.table_instr_start_va) {
                blocks[bid].jump_table = Some(jt);
            }
        }

        for i in 0..blocks.len() {
            let mut ex_targets = Vec::new();
            for ins in &blocks[i].instructions {
                if ins.get_op() == OpKind::Call
                    && let Some(&ex_va) = call_ex_map.get(&ins.get_next_address())
                    && let Some(&ex_bid) = va_to_block.get(&ex_va)
                    && !ex_targets.contains(&ex_bid)
                {
                    ex_targets.push(ex_bid);
                }
            }
            blocks[i].exception_targets = ex_targets;

            if let Some(ref alloc) = blocks[i].tlab_alloc
                && let Some(&cont_bid) = va_to_block.get(&alloc.continue_va)
            {
                blocks[i].successors = vec![cont_bid];
                continue;
            }
            if let Some(ref jt) = blocks[i].jump_table {
                let mut succs = Vec::new();
                for &tva in &jt.target_vas {
                    if let Some(&tid) = va_to_block.get(&tva)
                        && !succs.contains(&tid)
                    {
                        succs.push(tid);
                    }
                }
                if let Some(&did) = va_to_block.get(&jt.default_va)
                    && !succs.contains(&did)
                {
                    succs.push(did);
                }
                blocks[i].successors = succs;
                continue;
            }
            let last = blocks[i].instructions.last().cloned();
            let mut succs = Vec::new();
            if let Some(ins) = last {
                match ins.get_op() {
                    OpKind::Jmp => {
                        if let Some(Operand::BranchTarget(t)) = ins.get_operands().first()
                            && let Some(&tid) = va_to_block.get(t)
                        {
                            succs.push(tid);
                        }
                    }
                    OpKind::Jcc(_) => {
                        if Self::is_safepoint_or_stack_check_branch(&blocks[i], meta) {
                            if let Some(Operand::BranchTarget(t)) = ins.get_operands().first() {
                                let target_is_slow = Self::target_is_safepoint_slowpath(
                                    *t,
                                    &blocks,
                                    &va_to_block,
                                    meta,
                                );
                                if target_is_slow {
                                    if i + 1 < blocks.len() {
                                        succs.push(i + 1);
                                    }
                                } else if let Some(&tid) = va_to_block.get(t) {
                                    succs.push(tid);
                                }
                            }
                        } else if let Some((cut_idx, fast_bid)) =
                            Self::gc_write_barrier_fast_path(i, &blocks, &va_to_block, meta)
                        {
                            blocks[i].write_barrier_cut = Some(cut_idx);
                            if let Some(fb) = fast_bid {
                                succs.push(fb);
                            }
                        } else {
                            if let Some(Operand::BranchTarget(t)) = ins.get_operands().first()
                                && let Some(&tid) = va_to_block.get(t)
                            {
                                succs.push(tid);
                            }
                            if i + 1 < blocks.len() {
                                succs.push(i + 1);
                            }
                        }
                    }
                    OpKind::Ret | OpKind::Trap => {}
                    OpKind::Call if Self::is_noreturn_call(&ins, meta) => {}
                    _ => {
                        if i + 1 < blocks.len() {
                            succs.push(i + 1);
                        }
                    }
                }
            }
            blocks[i].successors = succs;
        }

        split_alloc::normalize(&mut blocks, meta);
        let mut reachable = HashSet::new();
        let mut queue = VecDeque::new();
        if !blocks.is_empty() {
            reachable.insert(0usize);
            queue.push_back(0usize);
        }
        while let Some(b) = queue.pop_front() {
            for &s in &blocks[b].successors {
                if reachable.insert(s) {
                    queue.push_back(s);
                }
            }
            for &ex in &blocks[b].exception_targets {
                if reachable.insert(ex) {
                    queue.push_back(ex);
                }
            }
        }

        let mut old_to_new = HashMap::new();
        let mut compacted = Vec::new();
        for blk in blocks {
            if reachable.contains(&blk.id) {
                let new_id = compacted.len();
                old_to_new.insert(blk.id, new_id);
                compacted.push(blk);
            }
        }
        for blk in &mut compacted {
            blk.id = old_to_new[&blk.id];
            blk.successors = blk
                .successors
                .iter()
                .filter_map(|s| old_to_new.get(s).copied())
                .collect();
            blk.exception_targets = blk
                .exception_targets
                .iter()
                .filter_map(|s| old_to_new.get(s).copied())
                .collect();
        }

        Self::from_blocks(compacted, frame_alloc_bytes)
    }

    fn detect_jump_tables(
        instrs: &[DecodedInstruction],
        image: &dyn BinaryImage,
        start_va: u64,
        end_va: u64,
    ) -> (Vec<JumpTableInfo>, Option<u64>) {
        let mut tables = Vec::new();
        let mut min_table_va: Option<u64> = None;

        for j in 3..instrs.len() {
            if instrs[j].get_op() != OpKind::Jmp {
                continue;
            }
            let [Operand::Reg { reg: jmp_reg, .. }] = instrs[j].get_operands() else {
                continue;
            };
            let jmp_reg = *jmp_reg;

            let prev_non_nop = |from: usize| -> Option<usize> {
                let mut k = from;
                while k > 0 {
                    k -= 1;
                    if instrs[k].get_op() != OpKind::Nop {
                        return Some(k);
                    }
                }
                None
            };

            let Some(add_i) = prev_non_nop(j) else {
                continue;
            };
            if instrs[add_i].get_op() != OpKind::Add {
                continue;
            }
            let [
                Operand::Reg { reg: add_dst, .. },
                Operand::Reg { reg: add_src, .. },
            ] = instrs[add_i].get_operands()
            else {
                continue;
            };
            if *add_dst != jmp_reg {
                continue;
            }
            let add_src = *add_src;

            let Some(movsx_i) = prev_non_nop(add_i) else {
                continue;
            };
            if !matches!(instrs[movsx_i].get_op(), OpKind::MovSx | OpKind::Mov) {
                continue;
            }
            let [Operand::Reg { reg: msx_dst, .. }, Operand::Mem(msx_mem)] =
                instrs[movsx_i].get_operands()
            else {
                continue;
            };
            if msx_mem.get_scale() != 4 || msx_mem.get_displacement() != 0 {
                continue;
            }
            let (lea_reg, off_reg) = if *msx_dst == add_src {
                (jmp_reg, add_src)
            } else if *msx_dst == jmp_reg {
                (add_src, jmp_reg)
            } else {
                continue;
            };
            let _ = off_reg;
            let index_reg = if msx_mem.get_base() == Some(lea_reg) {
                let Some(ir) = msx_mem.get_index() else {
                    continue;
                };
                ir
            } else {
                continue;
            };

            let Some(lea_i) = prev_non_nop(movsx_i) else {
                continue;
            };
            if instrs[lea_i].get_op() != OpKind::Lea {
                continue;
            }
            let [Operand::Reg { reg: lr, .. }, Operand::Mem(lea_mem)] =
                instrs[lea_i].get_operands()
            else {
                continue;
            };
            if *lr != lea_reg || lea_mem.get_base() != Some(RegId::Rip) {
                continue;
            }
            let table_va = lea_mem.get_displacement() as u64;
            if table_va < start_va || table_va >= end_va {
                continue;
            }

            let mut bounds: Option<(i32, u64)> = None;
            let mut cur_idx_reg = index_reg;
            let mut pending_jcc: Option<(ConditionCode, u64)> = None;
            let back_start = lea_i.saturating_sub(10);
            for k in (back_start..lea_i).rev() {
                let ins = &instrs[k];
                match ins.get_op() {
                    OpKind::Nop => continue,
                    OpKind::Jcc(cc)
                        if matches!(cc, ConditionCode::Above | ConditionCode::AboveEq)
                            && pending_jcc.is_none() =>
                    {
                        if let Some(Operand::BranchTarget(t)) = ins.get_operands().first()
                            && *t >= start_va
                            && *t < end_va
                        {
                            pending_jcc = Some((cc, *t));
                        }
                    }
                    OpKind::Mov | OpKind::MovSx | OpKind::MovZx if pending_jcc.is_none() => {
                        if let [Operand::Reg { reg: d, .. }, Operand::Reg { reg: s, .. }] =
                            ins.get_operands()
                            && *d == cur_idx_reg
                        {
                            cur_idx_reg = *s;
                        }
                    }
                    OpKind::Cmp => {
                        if let Some((cc, def_va)) = pending_jcc {
                            if let [Operand::Reg { reg: cr, .. }, Operand::Imm(max_imm)] =
                                ins.get_operands()
                                && *cr == cur_idx_reg
                                && *max_imm >= 0
                                && *max_imm <= 4096
                            {
                                let high = if cc == ConditionCode::Above {
                                    *max_imm as i32
                                } else {
                                    (*max_imm as i32) - 1
                                };
                                if high >= 0 {
                                    bounds = Some((high, def_va));
                                }
                            }
                            break;
                        }
                    }
                    OpKind::Call | OpKind::Jmp | OpKind::Ret => break,
                    _ => {}
                }
            }

            let Some((high, default_va)) = bounds else {
                continue;
            };
            let count = (high as usize) + 1;
            let table_byte_len = count * 4;
            let table_end_va = table_va.saturating_add(table_byte_len as u64);
            if table_end_va > end_va {
                continue;
            }
            let Ok(raw_table) = image.read_bytes_at_va(table_va, table_byte_len) else {
                continue;
            };
            let mut target_vas = Vec::with_capacity(count);
            let mut all_valid = true;
            for chunk in raw_table.chunks_exact(4) {
                let rel = i32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
                let tva = (table_va as i64).wrapping_add(rel as i64) as u64;
                if tva < start_va || tva >= end_va || (tva >= table_va && tva < table_end_va) {
                    all_valid = false;
                    break;
                }
                target_vas.push(tva);
            }
            if !all_valid || target_vas.is_empty() {
                continue;
            }

            min_table_va = Some(match min_table_va {
                Some(prev) => prev.min(table_va),
                None => table_va,
            });
            tables.push(JumpTableInfo {
                table_instr_start_va: instrs[lea_i].get_address(),
                jmp_va: instrs[j].get_address(),
                index_reg,
                low: 0,
                high,
                target_vas,
                default_va,
            });
        }

        (tables, min_table_va)
    }

    fn detect_tlab_allocations(
        instrs: &[DecodedInstruction],
        meta: &SvmMetadata,
    ) -> Vec<TlabAllocInfo> {
        let mut allocs = Vec::new();
        let heap = meta.get_heap();

        let mut i = 0usize;
        while i < instrs.len() {
            let is_tlab_top_load = instrs[i].get_op() == OpKind::Mov
                && matches!(
                    instrs[i].get_operands(),
                    [Operand::Reg { .. }, Operand::Mem(m)]
                    if m.get_base() == Some(RegId::R15) && m.get_displacement() == 0x28
                );
            if !is_tlab_top_load {
                i += 1;
                continue;
            }
            let Operand::Reg { reg: dst_reg, .. } = instrs[i].get_operands()[0] else {
                i += 1;
                continue;
            };

            let entry_va = instrs[i].get_address();
            let scan_end = (i + 35).min(instrs.len());
            let mut header = None;
            let mut len_reg: Option<RegId> = None;
            let mut len_imm: Option<i32> = None;
            let mut slow_target: Option<u64> = None;

            for (j, ins) in instrs.iter().enumerate().take(scan_end).skip(i + 1) {
                if slow_target.is_none()
                    && matches!(ins.get_op(), OpKind::Jcc(_))
                    && let Some(Operand::BranchTarget(t)) = ins.get_operands().first()
                    && *t > ins.get_address()
                {
                    slow_target = Some(*t);
                }
                if ins.get_op() == OpKind::Mov {
                    match ins.get_operands() {
                        [Operand::Mem(m), Operand::Imm(imm)]
                            if m.get_base() == Some(dst_reg)
                                && m.get_index().is_none()
                                && m.get_displacement() == 0
                                && m.get_size_bytes() == 4 =>
                        {
                            header = Some((j, *imm as u32));
                        }
                        [Operand::Mem(m), Operand::Reg { reg, .. }]
                            if m.get_base() == Some(dst_reg)
                                && m.get_index().is_none()
                                && m.get_displacement() == 4
                                && m.get_size_bytes() == 4 =>
                        {
                            len_reg = Some(*reg);
                        }
                        [Operand::Mem(m), Operand::Imm(imm)]
                            if m.get_base() == Some(dst_reg)
                                && m.get_index().is_none()
                                && m.get_displacement() == 4
                                && m.get_size_bytes() == 4 =>
                        {
                            len_imm = Some(*imm as i32);
                        }
                        _ => {}
                    }
                }
                if header.is_some_and(|(index, _)| j > index + 2) {
                    break;
                }
            }

            let Some((hidx, hdr_val)) = header else {
                i += 1;
                continue;
            };
            let Some(hub_off) = heap.decode_hub_from_header(hdr_val) else {
                i += 1;
                continue;
            };
            let Some(hub) = meta.find_hub_by_offset(hub_off) else {
                i += 1;
                continue;
            };

            let mut continue_va = None;
            if let Some(slow_va) = slow_target
                && let Some(sidx) = instrs.iter().position(|ins| ins.get_address() == slow_va)
            {
                for ins in instrs[sidx..].iter().take(80) {
                    if ins.get_op() == OpKind::Ret {
                        break;
                    }
                    if ins.get_op() == OpKind::Jmp
                        && let Some(Operand::BranchTarget(target)) = ins.get_operands().first()
                        && *target > entry_va
                        && *target < slow_va
                    {
                        continue_va = Some(*target);
                        break;
                    }
                }
            }

            if continue_va.is_none() {
                if !hub.is_array() {
                    continue_va = Some(instrs[hidx].get_next_address());
                } else {
                    for ins in instrs[hidx + 1..].iter().take(24) {
                        if matches!(ins.get_op(), OpKind::Jcc(_))
                            && let Some(Operand::BranchTarget(t)) = ins.get_operands().first()
                            && *t < ins.get_address()
                        {
                            continue_va = Some(ins.get_next_address());
                            break;
                        }
                    }
                }
            }

            if let Some(cont) = continue_va
                && cont > entry_va
            {
                let cont_idx = instrs
                    .iter()
                    .position(|ins| ins.get_address() >= cont)
                    .unwrap_or(instrs.len());

                let commit = instrs
                    .iter()
                    .enumerate()
                    .take(cont_idx)
                    .skip(i + 1)
                    .find_map(|(index, ins)| match ins.get_operands() {
                        [Operand::Mem(m), Operand::Reg { reg, .. }]
                            if ins.get_op() == OpKind::Mov
                                && m.get_base() == Some(RegId::R15)
                                && m.get_displacement() == 0x28 =>
                        {
                            Some((index, *reg))
                        }
                        _ => None,
                    });
                let bump_end_reg = commit.map(|(_, reg)| reg);
                let mut alloc_header_start = commit.map_or(i + 1, |(index, _)| index + 1);
                // Alignment padding may precede the fast-path null check.
                // Missing the check makes the entire initialization look
                // conditional, discarding even the straight-line captures.
                while alloc_header_start < cont_idx
                    && instrs[alloc_header_start].get_op() == OpKind::Nop
                {
                    alloc_header_start += 1;
                }
                if alloc_header_start + 1 < cont_idx
                    && instrs[alloc_header_start].get_op() == OpKind::Test
                    && matches!(
                        instrs[alloc_header_start].get_operands(),
                        [Operand::Reg { reg: a, .. }, Operand::Reg { reg: b, .. }]
                        if *a == dst_reg && *b == dst_reg
                    )
                    && matches!(instrs[alloc_header_start + 1].get_op(), OpKind::Jcc(_))
                {
                    alloc_header_start += 2;
                }

                let mut clobbered_regs: Vec<RegId> = Vec::new();
                if let Some(ber) = bump_end_reg {
                    clobbered_regs.push(ber);
                }

                let mut pre_instrs: Vec<DecodedInstruction> = Vec::new();
                if let Some((cidx, _)) = commit {
                    for ins in &instrs[i + 1..cidx] {
                        if ins.get_op() == OpKind::Nop
                            || matches!(ins.get_op(), OpKind::Jcc(_) | OpKind::Jmp)
                        {
                            continue;
                        }
                        let touches_tlab = ins.get_operands().iter().any(|op| match op {
                            Operand::Reg { reg, .. } => {
                                *reg == dst_reg || *reg == RegId::R15 || bump_end_reg == Some(*reg)
                            }
                            Operand::Mem(m) => {
                                m.get_base() == Some(RegId::R15)
                                    || m.get_base() == Some(dst_reg)
                                    || m.get_index() == Some(dst_reg)
                                    || (bump_end_reg.is_some()
                                        && (m.get_base() == bump_end_reg
                                            || m.get_index() == bump_end_reg))
                            }
                            _ => false,
                        });
                        if !touches_tlab {
                            pre_instrs.push(ins.clone());
                        }
                    }
                }

                let init = &instrs[alloc_header_start..cont_idx];
                let has_internal_cfg = init.iter().any(|ins| {
                    matches!(
                        ins.get_op(),
                        OpKind::Jcc(_)
                            | OpKind::Jmp
                            | OpKind::Call
                            | OpKind::Ret
                            | OpKind::RepStosb
                    )
                });

                let mut extra_allocs: Vec<ExtraTlabAlloc> = Vec::new();
                let mut extra_spills: Vec<(i64, RegId, JavaType)> = Vec::new();
                let mut post_instrs: Vec<DecodedInstruction> = Vec::new();

                let mut offset_regs: HashMap<i64, (RegId, usize)> = HashMap::new();
                let mut reg_to_offset: HashMap<RegId, i64> = HashMap::new();
                let mut fused_hubs: BTreeMap<i64, (JavaType, bool, &str)> = BTreeMap::new();
                let mut fused_lens: HashMap<i64, (Option<i32>, Option<RegId>)> = HashMap::new();

                for (k, ins) in init.iter().enumerate() {
                    if ins.get_op() == OpKind::Lea
                        && let [Operand::Reg { reg: r2, .. }, Operand::Mem(m)] = ins.get_operands()
                        && m.get_base() == Some(dst_reg)
                        && m.get_index().is_none()
                        && m.get_displacement() > 0
                    {
                        let foff = m.get_displacement();
                        offset_regs.entry(foff).or_insert((*r2, k));
                        reg_to_offset.entry(*r2).or_insert(foff);
                    }
                }

                for ins in init {
                    if ins.get_op() == OpKind::Mov
                        && let [Operand::Mem(m), Operand::Imm(imm)] = ins.get_operands()
                        && m.get_index().is_none()
                        && m.get_size_bytes() == 4
                    {
                        let target_off = if m.get_base() == Some(dst_reg)
                            && m.get_displacement() > 0
                            && offset_regs.contains_key(&m.get_displacement())
                        {
                            Some(m.get_displacement())
                        } else if m.get_displacement() == 0 {
                            m.get_base().and_then(|b| reg_to_offset.get(&b).copied())
                        } else {
                            None
                        };
                        if let Some(disp) = target_off
                            && let Some(h2_off) = heap.decode_hub_from_header(*imm as u32)
                            && let Some(h2) = meta.find_hub_by_offset(h2_off)
                        {
                            let ty2 = JavaType::from_hub_name(h2.get_name());
                            fused_hubs.insert(disp, (ty2, h2.is_array(), h2.get_name()));
                        }
                    }
                }

                for (&foff, &(_, is_farr, _)) in &fused_hubs {
                    if !is_farr {
                        continue;
                    }
                    let f_reg = offset_regs.get(&foff).map(|&(r, _)| r);
                    for ins in init {
                        if ins.get_op() == OpKind::Mov {
                            match ins.get_operands() {
                                [Operand::Mem(m), Operand::Imm(imm)]
                                    if m.get_index().is_none()
                                        && m.get_size_bytes() == 4
                                        && ((m.get_base() == Some(dst_reg)
                                            && m.get_displacement() == foff + 4)
                                            || (f_reg.is_some()
                                                && m.get_base() == f_reg
                                                && m.get_displacement() == 4)) =>
                                {
                                    fused_lens.insert(foff, (Some(*imm as i32), None));
                                }
                                [Operand::Mem(m), Operand::Reg { reg, .. }]
                                    if m.get_index().is_none()
                                        && m.get_size_bytes() == 4
                                        && ((m.get_base() == Some(dst_reg)
                                            && m.get_displacement() == foff + 4)
                                            || (f_reg.is_some()
                                                && m.get_base() == f_reg
                                                && m.get_displacement() == 4)) =>
                                {
                                    fused_lens.insert(foff, (None, Some(*reg)));
                                }
                                _ => {}
                            }
                        }
                    }
                }

                if !has_internal_cfg {
                    let mut fused_lea_indices: HashMap<usize, i64> = HashMap::new();
                    let mut fused_dst_regs: HashSet<RegId> = HashSet::new();
                    let mut sorted_fused_offs: Vec<i64> = Vec::new();
                    for (&foff, &(r2, lea_k)) in &offset_regs {
                        if fused_hubs.contains_key(&foff) {
                            fused_lea_indices.insert(lea_k, foff);
                            fused_dst_regs.insert(r2);
                            sorted_fused_offs.push(foff);
                        }
                    }
                    sorted_fused_offs.sort_unstable();
                    let mut emitted_fused_offs: HashSet<i64> = HashSet::new();
                    let mut zero_xmm_regs: HashSet<RegId> = HashSet::new();
                    for pin in &pre_instrs {
                        let pops = pin.get_operands();
                        if pin.get_op() == OpKind::XorFp
                            && pops.len() >= 2
                            && pops[0] == pops[1]
                            && (pops.len() == 2 || pops[1] == pops[2])
                            && let Operand::Reg { reg, .. } = pops[0]
                        {
                            zero_xmm_regs.insert(reg);
                            if !clobbered_regs.contains(&reg) {
                                clobbered_regs.push(reg);
                            }
                        }
                    }
                    for (k, ins) in init.iter().enumerate() {
                        if ins.get_op() == OpKind::Nop {
                            continue;
                        }
                        if let Some(&foff) = fused_lea_indices.get(&k) {
                            if let Some((ty2, is_farr, name)) = fused_hubs.get(&foff) {
                                let (r2, _) = offset_regs[&foff];
                                let (fl_imm, fl_reg) =
                                    fused_lens.get(&foff).copied().unwrap_or((None, None));
                                extra_allocs.push(ExtraTlabAlloc {
                                    dst_reg: r2,
                                    offset_in_primary: foff,
                                    hub_name: (*name).to_owned(),
                                    java_type: ty2.clone(),
                                    is_array: *is_farr,
                                    length_imm: fl_imm,
                                    length_reg: fl_reg,
                                    post_idx: post_instrs.len(),
                                });
                                emitted_fused_offs.insert(foff);
                            }
                            continue;
                        }
                        let ops = ins.get_operands();
                        if ins.get_op() == OpKind::XorFp
                            && ops.len() >= 2
                            && ops[0] == ops[1]
                            && (ops.len() == 2 || ops[1] == ops[2])
                        {
                            if let Operand::Reg { reg, .. } = ops[0] {
                                zero_xmm_regs.insert(reg);
                                if !clobbered_regs.contains(&reg) {
                                    clobbered_regs.push(reg);
                                }
                            }
                            post_instrs.push(ins.clone());
                            continue;
                        }
                        let is_boilerplate_store = match (ins.get_op(), ops) {
                            (OpKind::Mov, [Operand::Mem(m), Operand::Imm(imm)])
                                if m.get_base() == Some(dst_reg) && m.get_index().is_none() =>
                            {
                                let disp = m.get_displacement();
                                let is_primary_hdr = disp == 0
                                    || (hub.is_array() && disp == 4)
                                    || fused_hubs.contains_key(&disp)
                                    || (disp >= 4
                                        && fused_hubs
                                            .get(&(disp - 4))
                                            .is_some_and(|&(_, ia, _)| ia));
                                is_primary_hdr || *imm == 0
                            }
                            (OpKind::Mov, [Operand::Mem(m), Operand::Imm(imm)])
                                if m.get_index().is_none()
                                    && m.get_base()
                                        .is_some_and(|b| fused_dst_regs.contains(&b)) =>
                            {
                                let disp = m.get_displacement();
                                disp == 0
                                    || (disp == 4
                                        && m.get_base()
                                            .and_then(|b| reg_to_offset.get(&b))
                                            .and_then(|foff| fused_hubs.get(foff))
                                            .is_some_and(|&(_, ia, _)| ia))
                                    || *imm == 0
                            }
                            (OpKind::Mov, [Operand::Mem(m), Operand::Reg { .. }])
                                if m.get_base() == Some(dst_reg)
                                    && m.get_index().is_none()
                                    && ((hub.is_array() && m.get_displacement() == 4)
                                        || (m.get_displacement() >= 4
                                            && fused_hubs
                                                .get(&(m.get_displacement() - 4))
                                                .is_some_and(|&(_, ia, _)| ia))) =>
                            {
                                true
                            }
                            (
                                OpKind::VecMov | OpKind::MovSd | OpKind::MovSs,
                                [Operand::Mem(m), Operand::Reg { reg, .. }],
                            ) if m.get_index().is_none()
                                && zero_xmm_regs.contains(reg)
                                && (m.get_base() == Some(dst_reg)
                                    || m.get_base()
                                        .is_some_and(|b| fused_dst_regs.contains(&b))) =>
                            {
                                true
                            }
                            _ => false,
                        };
                        if is_boilerplate_store {
                            continue;
                        }
                        if !sorted_fused_offs.is_empty()
                            && let Some(Operand::Mem(m)) = ops.first()
                            && m.get_base() == Some(dst_reg)
                            && m.get_index().is_none()
                            && m.get_displacement() >= sorted_fused_offs[0]
                        {
                            let disp = m.get_displacement();
                            let owner_foff = sorted_fused_offs
                                .iter()
                                .rev()
                                .copied()
                                .find(|&foff| foff <= disp);
                            if let Some(foff) = owner_foff {
                                if emitted_fused_offs.contains(&foff) {
                                    let (sub_reg, _) = offset_regs[&foff];
                                    let mut new_ops = ops.to_vec();
                                    new_ops[0] = Operand::Mem(g2b_arch::MemOperand::new(
                                        Some(sub_reg),
                                        None,
                                        1,
                                        disp - foff,
                                        m.get_size_bytes(),
                                    ));
                                    post_instrs.push(DecodedInstruction::new(
                                        ins.get_address(),
                                        ins.get_length(),
                                        ins.get_op(),
                                        new_ops,
                                        ins.get_text().to_string(),
                                        false,
                                    ));
                                }
                                continue;
                            }
                        }
                        post_instrs.push(ins.clone());
                    }
                } else {
                    // An array zero-fill can save a live input in a register
                    // before REP STOSB clobbers RAX. The JVM initializes the
                    // array, but the saved value may feed the next object.
                    if hub.is_array()
                        && instrs[alloc_header_start..cont_idx].iter().all(|ins| {
                            !matches!(
                                ins.get_op(),
                                OpKind::Jcc(_) | OpKind::Jmp | OpKind::Call | OpKind::Ret
                            )
                        })
                        && instrs[alloc_header_start..cont_idx]
                            .iter()
                            .any(|ins| ins.get_op() == OpKind::RepStosb)
                    {
                        for ins in &instrs[alloc_header_start..cont_idx] {
                            if ins.get_op() == OpKind::RepStosb {
                                break;
                            }
                            if matches!(
                                ins.get_operands().first(),
                                Some(Operand::Reg {
                                    reg: RegId::Rax,
                                    ..
                                })
                            ) {
                                break;
                            }
                            if ins.get_op() == OpKind::Mov
                                && let [
                                    Operand::Reg { reg, .. },
                                    Operand::Reg {
                                        reg: RegId::Rax, ..
                                    },
                                ] = ins.get_operands()
                                && *reg != dst_reg
                                && dst_reg != RegId::Rax
                            {
                                post_instrs.push(ins.clone());
                            }
                        }
                    }
                    let mut alloc_reg_types: HashMap<RegId, JavaType> = HashMap::new();
                    alloc_reg_types.insert(dst_reg, JavaType::from_hub_name(hub.get_name()));
                    for (&foff, (ty2, is_farr, name)) in &fused_hubs {
                        let (r2, _) = offset_regs[&foff];
                        let (fl_imm, fl_reg) =
                            fused_lens.get(&foff).copied().unwrap_or((None, None));
                        extra_allocs.push(ExtraTlabAlloc {
                            dst_reg: r2,
                            offset_in_primary: foff,
                            hub_name: (*name).to_owned(),
                            java_type: ty2.clone(),
                            is_array: *is_farr,
                            length_imm: fl_imm,
                            length_reg: fl_reg,
                            post_idx: 0,
                        });
                        alloc_reg_types.insert(r2, ty2.clone());
                    }
                    for ins in init {
                        if ins.get_op() == OpKind::XorFp {
                            let ops = ins.get_operands();
                            if ops.len() >= 2
                                && ops[0] == ops[1]
                                && (ops.len() == 2 || ops[1] == ops[2])
                                && let Operand::Reg { reg, .. } = ops[0]
                                && !clobbered_regs.contains(&reg)
                            {
                                clobbered_regs.push(reg);
                            }
                        } else if ins.get_op() == OpKind::Mov
                            && let [Operand::Mem(m), Operand::Reg { reg: sreg, .. }] =
                                ins.get_operands()
                            && m.get_base() == Some(RegId::Rsp)
                            && m.get_index().is_none()
                            && let Some(ty) = alloc_reg_types.get(sreg)
                        {
                            extra_spills.push((m.get_displacement(), *sreg, ty.clone()));
                        }
                    }
                }

                let is_array = hub.is_array();
                let java_type = JavaType::from_hub_name(hub.get_name());
                allocs.push(TlabAllocInfo {
                    entry_va,
                    continue_va: cont,
                    dst_reg,
                    length_reg: len_reg,
                    length_imm: len_imm,
                    hub_name: hub.get_name().to_string(),
                    java_type,
                    is_array,
                    extra_allocs,
                    extra_spills,
                    pre_instrs,
                    post_instrs,
                    clobbered_regs,
                });
                if cont_idx > i {
                    i = cont_idx;
                    continue;
                }
            }
            i += 1;
        }

        allocs
    }

    pub fn is_safepoint_or_stack_check_branch(block: &MachineBlock, meta: &SvmMetadata) -> bool {
        let len = block.instructions.len();
        if len < 2 {
            return false;
        }
        let branch = &block.instructions[len - 1];
        if !matches!(branch.get_op(), OpKind::Jcc(_)) {
            return false;
        }
        if let Some(Operand::BranchTarget(t)) = branch.get_operands().first()
            && let Some(m) = meta.get_code_info().find_method_at(*t)
        {
            let qn = m.get_qualified_name();
            if qn.contains("StackOverflowCheckImpl")
                || qn.contains("SafepointSlowpath")
                || qn.contains("enterSlowPathSafepointCheck")
            {
                return true;
            }
        }
        let prev = &block.instructions[len - 2];
        if prev.get_op() == OpKind::Cmp {
            for op in prev.get_operands() {
                if let Operand::Mem(m) = op
                    && m.get_base() == Some(RegId::R15)
                    && (m.get_displacement() == 0x08 || m.get_displacement() == 0x10)
                {
                    return true;
                }
            }
        }
        false
    }

    pub fn write_barrier_tail_start(block: &MachineBlock) -> Option<(usize, u64, bool)> {
        let mut non_nops: [Option<usize>; 2] = [None; 2];
        let mut found = 0usize;
        for idx in (0..block.instructions.len()).rev() {
            if block.instructions[idx].get_op() == OpKind::Nop {
                continue;
            }
            non_nops[found] = Some(idx);
            found += 1;
            if found == 2 {
                break;
            }
        }
        if found < 2 {
            return None;
        }
        let branch = &block.instructions[non_nops[0]?];
        let test_idx = non_nops[1]?;
        let test_ins = &block.instructions[test_idx];

        let is_je = match branch.get_op() {
            OpKind::Jcc(ConditionCode::Ne) => false,
            OpKind::Jcc(ConditionCode::Eq) => true,
            _ => return None,
        };
        if test_ins.get_op() != OpKind::Test {
            return None;
        }
        let [
            Operand::Reg {
                reg: test_reg,
                width_bits: 8,
            },
            Operand::Imm(2),
        ] = test_ins.get_operands()
        else {
            return None;
        };

        let mut hdr_load_idx = None;
        let mut skipped_non_nop = 0usize;
        for idx in (0..test_idx).rev() {
            let ins = &block.instructions[idx];
            let op = ins.get_op();
            if op == OpKind::Nop {
                continue;
            }
            if op == OpKind::Mov
                && let [Operand::Reg { reg: lr, .. }, Operand::Mem(m)] = ins.get_operands()
                && *lr == *test_reg
                && m.get_displacement() == 0
                && m.get_index().is_none()
                && m.get_size_bytes() == 4
            {
                hdr_load_idx = Some(idx);
                break;
            }
            if matches!(
                op,
                OpKind::Call | OpKind::Jmp | OpKind::Jcc(_) | OpKind::Ret
            ) {
                break;
            }
            if let Some(Operand::Reg { reg: dst, .. }) = ins.get_operands().first()
                && *dst == *test_reg
                && !matches!(op, OpKind::Cmp | OpKind::Test)
            {
                break;
            }
            skipped_non_nop += 1;
            if skipped_non_nop >= 5 {
                break;
            }
        }
        let load_idx = hdr_load_idx?;
        let cut_idx = if skipped_non_nop == 0 {
            load_idx
        } else {
            test_idx
        };
        if let Some(Operand::BranchTarget(target_va)) = branch.get_operands().first() {
            return Some((cut_idx, *target_va, is_je));
        }
        None
    }

    fn block_is_gc_write_barrier_body(block: &MachineBlock, meta: &SvmMetadata) -> bool {
        for ins in &block.instructions {
            if ins.get_op() == OpKind::Test
                && matches!(
                    ins.get_operands(),
                    [Operand::Reg { width_bits: 8, .. }, Operand::Imm(1)]
                )
            {
                return true;
            }
            if ins.get_op() == OpKind::And
                && matches!(
                    ins.get_operands(),
                    [Operand::Reg { .. }, Operand::Imm(-0x80000)]
                )
            {
                return true;
            }
            if ins.get_op() == OpKind::Call
                && let Some(Operand::BranchTarget(ct)) = ins.get_operands().first()
                && let Some(cm) = meta.get_code_info().find_method_at(*ct)
            {
                let qn = cm.get_qualified_name();
                if qn.contains("BarrierSnippets.")
                    || qn.contains("CardTable.")
                    || qn.contains("RememberedSet.")
                {
                    return true;
                }
            }
        }
        false
    }

    pub fn gc_write_barrier_fast_path(
        block_idx: usize,
        all_blocks: &[MachineBlock],
        va_to_block: &HashMap<u64, usize>,
        meta: &SvmMetadata,
    ) -> Option<(usize, Option<usize>)> {
        let (cut_idx, target_va, is_je) = Self::write_barrier_tail_start(&all_blocks[block_idx])?;
        if is_je {
            if block_idx + 1 >= all_blocks.len() {
                return None;
            }
            if !Self::block_is_gc_write_barrier_body(&all_blocks[block_idx + 1], meta) {
                return None;
            }
            let fast_bid = va_to_block.get(&target_va).copied();
            Some((cut_idx, fast_bid))
        } else {
            let &slow_bid = va_to_block.get(&target_va)?;
            if !Self::block_is_gc_write_barrier_body(&all_blocks[slow_bid], meta) {
                return None;
            }
            let fast_bid = if block_idx + 1 < all_blocks.len() {
                Some(block_idx + 1)
            } else {
                None
            };
            Some((cut_idx, fast_bid))
        }
    }

    fn target_is_safepoint_slowpath(
        target_va: u64,
        blocks: &[MachineBlock],
        va_to_block: &HashMap<u64, usize>,
        meta: &SvmMetadata,
    ) -> bool {
        if let Some(m) = meta.get_code_info().find_method_at(target_va) {
            let qn = m.get_qualified_name();
            if qn.contains("StackOverflowCheckImpl")
                || qn.contains("SafepointSlowpath")
                || qn.contains("enterSlowPathSafepointCheck")
            {
                return true;
            }
        }
        if let Some(&bid) = va_to_block.get(&target_va) {
            for ins in &blocks[bid].instructions {
                if ins.get_op() == OpKind::Call
                    && let Some(Operand::BranchTarget(ct)) = ins.get_operands().first()
                    && let Some(cm) = meta.get_code_info().find_method_at(*ct)
                {
                    let qn = cm.get_qualified_name();
                    if qn.contains("SafepointSlowpath")
                        || qn.contains("enterSlowPathSafepointCheck")
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub fn is_noreturn_call(ins: &DecodedInstruction, meta: &SvmMetadata) -> bool {
        if ins.get_op() != OpKind::Call {
            return false;
        }
        if let Some(Operand::BranchTarget(target)) = ins.get_operands().first()
            && let Some(m) = meta.get_code_info().find_method_at(*target)
        {
            let qn = m.get_qualified_name();
            return qn.contains("ImplicitExceptions.throw")
                || qn.contains("ExceptionUnwind.unwind")
                || qn.contains("StackOverflowCheckImpl.throw")
                || qn.contains("Preconditions.outOfBounds")
                || qn.contains("SnippetRuntime.unsupportedFeature");
        }
        false
    }

    pub fn get_blocks(&self) -> &[MachineBlock] {
        &self.blocks
    }

    pub fn get_block_by_va(&self, va: u64) -> Option<usize> {
        self.va_to_block.get(&va).copied()
    }

    pub fn get_frame_alloc_bytes(&self) -> i64 {
        self.frame_alloc_bytes
    }
}
