//! `STITCHWORT_OPEN_COUNTS` (SW-7428): the report names the readers a
//! `let`-chain's values are read back through.

use stitchwort_driver::driver::Session;

const STACK: usize = 64 << 20;

const CHAIN: &str = "def f (a: Nat): Nat :=\n  \
    let x0 := a\n  \
    let x1 := match x0 with | 0 => a | _ => x0 + 1\n  \
    let x2 := match x1 with | 0 => a | _ => x1 + 1\n  \
    let x3 := match x2 with | 0 => a | _ => x2 + 1\n  \
    match x3 with | 0 => a | _ => x3\n";

/// A chain of `let`s bound to `match`es checks, and the report has its
/// tables, with the nodes the occurrence search's read-backs wrote.
#[test]
fn a_let_chain_prints_the_open_tables() {
    stitchwort_core::open_counts::force_on_for_tests();
    let loaded = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| Session::for_stack(STACK).load("test.sw", CHAIN).err())
        .unwrap()
        .join()
        .unwrap();
    assert!(loaded.is_none(), "{loaded:#?}");
    let report = stitchwort_core::open_counts::report().expect("counts are on");
    assert!(report.starts_with("open counts"), "{report}");
    assert!(report.contains("by scope and entry"), "{report}");
    let row = report
        .lines()
        .find(|l| l.ends_with("  value_forms"))
        .unwrap_or_else(|| panic!("no value_forms scope row:\n{report}"));
    let nodes: u64 = row.split_whitespace().nth(2).unwrap().parse().unwrap();
    assert!(nodes > 0, "{row}");
}
