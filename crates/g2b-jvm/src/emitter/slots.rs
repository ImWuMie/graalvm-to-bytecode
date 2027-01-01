//! Local slots 0..=3 have one-byte load and store instructions. The caller
//! has already fixed the argument slots and sorted temporaries by first use.
use super::*;
use std::cmp::Reverse;

pub(super) fn prefer_short_opcodes(
    locals: &mut [&JirLocal],
    first_free: u16,
    uses: &HashMap<u32, (usize, usize)>,
) {
    let available = usize::from(4u16.saturating_sub(first_free));
    if available == 0 {
        return;
    }
    let hits = |l: &JirLocal| uses[&l.get_id().0].1;
    let mut width = 0;
    let mut best = 0;
    for l in locals.iter() {
        if width < available {
            best += hits(l);
        }
        width += usize::from(l.get_java_type().get_slot_size());
    }
    // Methods requiring WIDE have another cost boundary at slot 256.
    // Leave that independent assignment unchanged.
    if width <= available || width + usize::from(first_free) > 256 {
        return;
    }

    let (mut wide, mut narrow): (Vec<_>, Vec<_>) = locals
        .iter()
        .copied()
        .partition(|l| l.get_java_type().get_slot_size() == 2);
    wide.sort_by_key(|l| Reverse(hits(l)));
    narrow.sort_by_key(|l| Reverse(hits(l)));

    // Only a wide local's starting slot is encoded. Its second word may
    // occupy slot 4. Try each feasible number of wide locals, putting
    // those after the single-slot locals, and keep first use on ties.
    let mut chosen = Vec::new();
    for w in 0..=wide.len().min(available.div_ceil(2)) {
        let n = narrow.len().min(available - (2 * w).saturating_sub(1));
        let picks = narrow[..n].iter().chain(&wide[..w]);
        let saved = picks.clone().map(|l| hits(l)).sum();
        if saved > best {
            best = saved;
            chosen = picks.map(|l| l.get_id()).collect();
        }
    }
    if !chosen.is_empty() {
        locals.sort_by_key(|l| {
            chosen
                .iter()
                .position(|&id| id == l.get_id())
                .unwrap_or(usize::MAX)
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use g2b_ir::jir::LocalId;

    #[test]
    fn wide_local_may_start_in_slot_three_and_ties_stay_stable() {
        let values = [
            JavaType::Long,
            JavaType::Double,
            JavaType::Int,
            JavaType::Int,
        ];
        let temps: Vec<_> = values
            .into_iter()
            .enumerate()
            .map(|(i, t)| JirLocal::new(LocalId(i as u32), String::new(), t, false))
            .collect();
        let original: Vec<_> = temps.iter().collect();
        let counts = [2, 9, 4, 3]
            .into_iter()
            .enumerate()
            .map(|(i, n)| (i as u32, (i, n)))
            .collect();
        let mut order = original.clone();
        prefer_short_opcodes(&mut order, 4, &counts);
        assert_eq!(
            order.iter().map(|l| l.get_id().0).collect::<Vec<_>>(),
            [0, 1, 2, 3]
        );
        prefer_short_opcodes(&mut order, 2, &counts);
        assert_eq!(
            order.iter().map(|l| l.get_id().0).collect::<Vec<_>>(),
            [2, 1, 0, 3]
        );
        let equal = (0..4).map(|i| (i, (i as usize, 1))).collect();
        prefer_short_opcodes(&mut order, 2, &equal);
        assert_eq!(
            order.iter().map(|l| l.get_id().0).collect::<Vec<_>>(),
            [2, 1, 0, 3]
        );
    }
}
