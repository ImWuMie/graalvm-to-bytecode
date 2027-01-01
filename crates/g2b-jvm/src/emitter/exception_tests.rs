use super::ClassEmitter;

type Entry = (u16, u16, u16, u16);

fn active(entries: &[Entry], pc: u16) -> Vec<(u16, u16)> {
    entries
        .iter()
        .filter_map(|&(s, e, h, t)| (s <= pc && pc < e).then_some((h, t)))
        .collect()
}

fn check(input: &[Entry], expected: &[Entry]) {
    let mut actual = input.to_vec();
    ClassEmitter::coalesce_exception_table(&mut actual);
    for pc in 0..=input.iter().map(|e| e.1).max().unwrap_or(0) {
        assert_eq!(active(input, pc), active(&actual, pc), "at BCI {pc}");
    }
    assert_eq!(actual, expected);
}

#[test]
fn merges_complete_catch_lists_in_lookup_order() {
    check(
        &[
            (4, 8, 23, 9),
            (0, 4, 23, 9),
            (0, 4, 16, 3),
            (4, 8, 16, 3),
            (8, 10, 23, 9),
            (8, 10, 16, 3),
        ],
        &[(0, 10, 23, 9), (0, 10, 16, 3)],
    );
}

#[test]
fn shares_outer_catch_without_reordering_inner_catches() {
    check(
        &[
            (0, 3, 24, 4),
            (0, 3, 33, 0),
            (3, 6, 15, 3),
            (3, 6, 33, 0),
            (6, 10, 33, 0),
        ],
        &[(0, 3, 24, 4), (3, 6, 15, 3), (0, 10, 33, 0)],
    );
}

#[test]
fn gaps_changes_of_priority_and_overlapping_ranges_are_barriers() {
    for input in [
        &[(0, 3, 10, 1), (3, 5, 10, 2), (6, 9, 10, 2)][..],
        &[(0, 3, 10, 1), (0, 3, 20, 2), (3, 6, 20, 2), (3, 6, 10, 1)],
        &[(4, 7, 10, 1), (0, 5, 20, 0), (7, 10, 10, 1)],
    ] {
        check(input, input);
    }
}
