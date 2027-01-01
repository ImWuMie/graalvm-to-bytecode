//! Recover the integer words of RIP-relative vector constants stored by
//! an inlined constructor. Ignore array data, headers and reference slots.
use super::*;
use g2b_arch::{OpKind, Operand, RegId};
use g2b_binary::BinaryImage;

pub(super) fn packed_fields(
    site: &Site,
    block: &JirBlock,
    cfg: &MachineCfg,
    image: &dyn BinaryImage,
    types: &FieldSkeleton,
    inputs: &mut Vec<Evidence>,
) {
    let Some(size) = types.get_min_concrete_instance_size(&site.concrete) else {
        return;
    };
    let raw = site.concrete.replace('/', ".");
    let target = cfg
        .get_blocks()
        .iter()
        .filter_map(|b| b.tlab_alloc.as_ref())
        .filter_map(|a| {
            if a.hub_name == raw {
                return Some((a, 0));
            }
            a.extra_allocs
                .iter()
                .find(|e| e.hub_name == raw)
                .map(|e| (a, e.offset_in_primary))
        })
        .min_by_key(|(a, _)| a.entry_va.abs_diff(block.get_source_va()));
    let Some((a, base)) = target else {
        return;
    };
    let mut vectors = HashMap::new();
    let mut words = BTreeMap::new();
    let mut bases = HashMap::from([(a.dst_reg, -base)]);
    for sub in &a.extra_allocs {
        bases.insert(sub.dst_reg, sub.offset_in_primary - base);
    }
    let next = cfg
        .get_block_by_va(a.continue_va)
        .map(|i| &cfg.get_blocks()[i]);
    for ins in a
        .pre_instrs
        .iter()
        .chain(&a.post_instrs)
        .chain(next.into_iter().flat_map(|b| &b.instructions))
    {
        if ins.get_address() >= a.continue_va
            && matches!(
                ins.get_op(),
                OpKind::Call | OpKind::Jmp | OpKind::Jcc(_) | OpKind::Ret
            )
        {
            break;
        }
        if let Some(Operand::Reg { reg, .. }) = ins.get_operands().first() {
            vectors.remove(reg);
        }
        if ins.get_op() == OpKind::Mov
            && let [Operand::Reg { reg: dst, .. }, Operand::Reg { reg: src, .. }] =
                ins.get_operands()
            && let Some(&off) = bases.get(src)
        {
            bases.insert(*dst, off);
        }
        if ins.get_op() != OpKind::VecMov {
            continue;
        }
        match ins.get_operands() {
            [Operand::Reg { reg, .. }, Operand::Mem(m)]
                if m.get_base() == Some(RegId::Rip) && m.get_index().is_none() =>
            {
                if let Ok(data) = image
                    .read_bytes_at_va(m.get_displacement() as u64, usize::from(m.get_size_bytes()))
                {
                    vectors.insert(*reg, data);
                }
            }
            [Operand::Mem(m), Operand::Reg { reg, .. }] if m.get_index().is_none() => {
                let Some(&add) = m.get_base().and_then(|reg| bases.get(&reg)) else {
                    continue;
                };
                let Some(data) = vectors.get(reg) else {
                    continue;
                };
                let offset = m.get_displacement() + add;
                for (i, word) in data
                    .chunks_exact(4)
                    .take(usize::from(m.get_size_bytes()) / 4)
                    .enumerate()
                {
                    let Ok(off) = usize::try_from(offset + i as i64 * 4) else {
                        continue;
                    };
                    if off >= 4
                        && off + 4 <= size
                        && !types.is_monitor_offset(&site.concrete, off)
                        && types.is_known_reference_offset(&site.concrete, off) == Some(false)
                    {
                        words.insert(off, i32::from_le_bytes(word.try_into().unwrap()));
                    }
                }
            }
            _ => {}
        }
    }
    for (&off, &word) in &words {
        // A floating point copy of a neighboring integer (e.g. a scaled
        // dimension) is not an additional integer parameter.
        if word != 0
            && words
                .values()
                .any(|&v| v != word && (v as f32).to_bits() == word as u32)
        {
            continue;
        }
        if !inputs.iter().any(|e| e.field == Some(off)) {
            inputs.push(Evidence {
                value: JirExpr::ConstInt(word),
                field: Some(off),
                available: site.pos.1,
            });
        }
    }
}
