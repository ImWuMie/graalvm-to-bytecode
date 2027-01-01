//! Native Image can reserve a contiguous group of objects or allocate
//! the same objects separately if the reservation fails. The latter path
//! already has typed allocations, including spills of intermediate objects.
//! Use it for both outcomes only after checking the two allocation lists.
use super::*;

pub(super) fn normalize(blocks: &mut [MachineBlock], meta: &SvmMetadata) {
    for id in 0..blocks.len() {
        let Some((start, prep, individual)) = split_path(blocks, id, |header| {
            let offset = meta.get_heap().decode_hub_from_header(header)?;
            Some(meta.find_hub_by_offset(offset)?.get_name())
        }) else {
            continue;
        };
        // The capacity check, commit and null test implement allocation
        // strategy only. Keep the intervening argument setup exactly once.
        blocks[id].instructions.truncate(start);
        blocks[id].successors = vec![prep];
        let before_test = blocks[prep].instructions.len() - 2;
        blocks[prep].instructions.truncate(before_test);
        blocks[prep].successors = vec![individual];
    }
}

fn split_path<'a>(
    blocks: &[MachineBlock],
    id: usize,
    hub: impl Fn(u32) -> Option<&'a str>,
) -> Option<(usize, usize, usize)> {
    let head = &blocks[id];
    let &[fail, commit] = head.successors.as_slice() else {
        return None;
    };
    if head.tlab_alloc.is_some()
        || !head.exception_targets.is_empty()
        || head.instructions.last()?.get_op() != OpKind::Jcc(ConditionCode::Above)
    {
        return None;
    }
    let start = head
        .instructions
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, i)| i.get_op() != OpKind::Nop)
        .nth(3)?
        .0;
    let mut ops = head.instructions[start..]
        .iter()
        .filter(|i| i.get_op() != OpKind::Nop);
    let top = ops.next()?;
    let bump = ops.next()?;
    let check = ops.next()?;
    let [
        Operand::Reg {
            reg: base,
            width_bits: 64,
        },
        Operand::Mem(source),
    ] = top.get_operands()
    else {
        return None;
    };
    let [
        Operand::Reg {
            reg: end,
            width_bits: 64,
        },
        Operand::Mem(delta),
    ] = bump.get_operands()
    else {
        return None;
    };
    if top.get_op() != OpKind::Mov
        || source.get_base() != Some(RegId::R15)
        || source.get_index().is_some()
        || source.get_size_bytes() != 8
        || bump.get_op() != OpKind::Lea
        || base == end
        || delta.get_base() != Some(*base)
        || delta.get_index().is_some()
        || delta.get_displacement() <= 0
        || check.get_op() != OpKind::Cmp
        || !matches!(check.get_operands(),
            [Operand::Reg { reg, width_bits: 64 }, Operand::Mem(m)]
            if reg == end && m.get_base() == source.get_base() && m.get_index().is_none() && m != source)
        || ops.count() != 1
    {
        return None;
    }
    let &[prep] = blocks[commit].successors.as_slice() else {
        return None;
    };
    let [store] = blocks[commit].instructions.as_slice() else {
        return None;
    };
    let [zero, branch] = blocks[fail].instructions.as_slice() else {
        return None;
    };
    if store.get_op() != OpKind::Mov
        || !matches!(store.get_operands(),
            [Operand::Mem(m), Operand::Reg { reg, .. }] if m == source && reg == end)
        || blocks[fail].successors != [prep]
        || branch.get_op() != OpKind::Jmp
        || zero.get_op() != OpKind::Mov
        || !matches!(zero.get_operands(),
            [Operand::Reg { reg, .. }, Operand::Imm(0)] if reg == base)
    {
        return None;
    }
    let setup = &blocks[prep];
    let &[individual, group] = setup.successors.as_slice() else {
        return None;
    };
    let [.., test, jump] = setup.instructions.as_slice() else {
        return None;
    };
    if test.get_op() != OpKind::Test
        || jump.get_op() != OpKind::Jcc(ConditionCode::Eq)
        || !matches!(test.get_operands(),
            [Operand::Reg { reg: a, width_bits: 64 }, Operand::Reg { reg: b, width_bits: 64 }]
            if a == base && b == base)
        || [fail, commit, prep, group].iter().any(|&i| {
            let b = &blocks[i];
            !b.exception_targets.is_empty() || b.tlab_alloc.is_some() || b.jump_table.is_some()
        })
        || blocks.iter().any(|b| {
            b.exception_targets.contains(&prep)
                || (b.id != fail && b.id != commit && b.successors.contains(&prep))
        })
        || setup.instructions[..setup.instructions.len() - 2]
            .iter()
            .any(|i| {
                i.get_op() == OpKind::Call
                    || i.get_operands().iter().any(|op| match op {
                        Operand::Reg { reg, .. } => reg == base,
                        Operand::Mem(m) => {
                            m.get_base() == Some(*base) || m.get_index() == Some(*base)
                        }
                        _ => false,
                    })
            })
    {
        return None;
    }
    let packed = &blocks[group];
    let &[join] = packed.successors.as_slice() else {
        return None;
    };
    let expected = packed_hubs(packed, *base, delta.get_displacement(), hub)?;
    let actual = individual_hubs(blocks, individual, join)?;
    (actual == expected).then_some((start, prep, individual))
}

fn packed_hubs<'a>(
    packed: &MachineBlock,
    base: RegId,
    size: i64,
    hub: impl Fn(u32) -> Option<&'a str>,
) -> Option<Vec<&'a str>> {
    let mut objects = BTreeMap::from([(0, None)]);
    for ins in &packed.instructions {
        if !matches!(
            ins.get_op(),
            OpKind::Mov
                | OpKind::VecMov
                | OpKind::Lea
                | OpKind::Sub
                | OpKind::Shr
                | OpKind::Nop
                | OpKind::Jmp
        ) {
            return None;
        }
        match ins.get_operands() {
            [Operand::Reg { .. }, Operand::Mem(m)]
                if ins.get_op() == OpKind::Lea
                    && m.get_base() == Some(base)
                    && m.get_index().is_none() =>
            {
                let off = m.get_displacement();
                if off < 0 || off >= size {
                    return None;
                }
                objects.entry(off).or_insert(None);
            }
            [Operand::Mem(m), value] if m.get_base() == Some(base) && m.get_index().is_none() => {
                let off = m.get_displacement();
                if off < 0 || off.checked_add(i64::from(m.get_size_bytes()))? > size {
                    return None;
                }
                if let Some(entry) = objects.get_mut(&off) {
                    let Operand::Imm(raw) = value else {
                        return None;
                    };
                    if ins.get_op() != OpKind::Mov || m.get_size_bytes() != 4 || entry.is_some() {
                        return None;
                    }
                    *entry = Some(hub(*raw as u32)?);
                }
            }
            [Operand::Mem(m), ..]
                if m.get_base() != Some(RegId::Rsp) || m.get_index().is_some() =>
            {
                return None;
            }
            _ => {}
        }
    }
    if objects.len() < 2 {
        return None;
    }
    objects.into_values().collect()
}

fn individual_hubs(blocks: &[MachineBlock], individual: usize, join: usize) -> Option<Vec<&str>> {
    let mut actual = Vec::new();
    let mut cursor = individual;
    let mut seen = HashSet::new();
    while cursor != join {
        let b = &blocks[cursor];
        if !seen.insert(cursor) || !b.exception_targets.is_empty() {
            return None;
        }
        if let Some(a) = &b.tlab_alloc {
            actual.push(a.hub_name.as_str());
            actual.extend(a.extra_allocs.iter().map(|extra| extra.hub_name.as_str()));
        } else if b.instructions.iter().any(|i| i.get_op() == OpKind::Call) {
            return None;
        }
        let &[next] = b.successors.as_slice() else {
            return None;
        };
        cursor = next;
    }
    Some(actual)
}

#[cfg(test)]
mod tests {
    use super::*;
    use g2b_arch::{InstructionDecoder, X86_64Decoder};

    fn block(id: usize, bytes: &[u8], successors: Vec<usize>) -> MachineBlock {
        let start_va = 0x1000 + id as u64 * 64;
        MachineBlock {
            id,
            start_va,
            successors,
            instructions: X86_64Decoder::new()
                .decode_block_fast(bytes, start_va)
                .unwrap(),
            exception_targets: vec![],
            tlab_alloc: None,
            jump_table: None,
            write_barrier_cut: None,
        }
    }

    fn allocation(id: usize, name: &str) -> MachineBlock {
        let mut b = block(id, &[], vec![id + 1]);
        b.tlab_alloc = Some(TlabAllocInfo {
            entry_va: b.start_va,
            continue_va: b.start_va + 64,
            dst_reg: RegId::Rax,
            length_reg: None,
            length_imm: None,
            hub_name: name.into(),
            java_type: JavaType::Object(name.into()),
            is_array: false,
            extra_allocs: vec![],
            extra_spills: vec![],
            pre_instrs: vec![],
            post_instrs: vec![],
            clobbered_regs: vec![],
        });
        b
    }

    fn paths() -> Vec<MachineBlock> {
        vec![
            block(
                0,
                &[
                    0x90, // setup before the reservation
                    0x4d, 0x8b, 0x47, 0x28, // mov r8,[r15+40]
                    0x4d, 0x8d, 0x48, 0x20, // lea r9,[r8+32]
                    0x4d, 0x3b, 0x4f, 0x20, // cmp r9,[r15+32]
                    0x77, 0x02, // ja
                ],
                vec![1, 2],
            ),
            block(1, &[0x41, 0xb8, 0, 0, 0, 0, 0xeb, 0], vec![3]), // mov r8d,0 and jmp
            block(2, &[0x4d, 0x89, 0x4f, 0x28], vec![3]),          // mov [r15+40],r9
            block(
                3,
                &[0x48, 0x89, 0xd1, 0x4d, 0x85, 0xc0, 0x74, 1],
                vec![5, 4],
            ),
            block(
                4,
                &[
                    0x49, 0x8d, 0x48, 0x10, // lea rcx,[r8+16]
                    0x41, 0xc7, 0, 0x11, 0, 0, 0, // mov dword ptr [r8],17
                    0x41, 0xc7, 0x40, 0x10, 0x22, 0, 0, 0, // mov dword ptr [r8+16],34
                ],
                vec![7],
            ),
            allocation(5, "First"),
            allocation(6, "Second"),
            block(7, &[0xc3], vec![]),
        ]
    }

    fn hub(header: u32) -> Option<&'static str> {
        match header {
            0x11 => Some("First"),
            0x22 => Some("Second"),
            _ => None,
        }
    }

    #[test]
    fn matching_allocations_keep_the_setup_and_share_a_join() {
        let mut blocks = paths();
        assert_eq!(split_path(&blocks, 0, hub), Some((1, 3, 5)));
        assert_eq!(split_path(&blocks, 0, |_| None), None);
        blocks[6].successors = vec![5];
        assert_eq!(split_path(&blocks, 0, hub), None);
        let mut blocks = paths();
        blocks[5].tlab_alloc.as_mut().unwrap().hub_name = "Other".into();
        assert_eq!(split_path(&blocks, 0, hub), None);
    }

    #[test]
    fn never_skip_side_effects_or_redirect_a_shared_setup_block() {
        for bytes in [
            &[0xe8, 0, 0, 0, 0][..],   // call
            &[0x48, 0x89, 0x01],       // mov [rcx],rax
            &[0x49, 0x89, 0x40, 0x1c], // extends beyond the reservation
        ] {
            let mut blocks = paths();
            blocks[4]
                .instructions
                .extend(block(8, bytes, vec![]).instructions);
            assert_eq!(split_path(&blocks, 0, hub), None);
        }
        let mut blocks = paths();
        blocks.push(block(8, &[0xeb, 0], vec![3]));
        assert_eq!(split_path(&blocks, 0, hub), None);
    }
}
