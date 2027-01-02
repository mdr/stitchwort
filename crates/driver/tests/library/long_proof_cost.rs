//! Guards the steps of a `cases` on a map whose proof that its keys are in
//! order is long: each key put in again doubles it, so it has millions of nodes
//! with eight, while the map has one key. Which variables the type of a fact
//! mentions was read again for every argument to be found, each time at 2 M
//! steps: a read that long is cut short, and the small term that is read in its
//! place wasn't kept for being small (SW-9421).

use stitchwort_driver::driver::Session;

const STACK: usize = 64 * 1024 * 1024;

const PROGRAM: &str = "import Std (Bool, Map, Nat)

def doubledMap (turns: Nat): Map Nat Nat := match turns with
  | Zero => Map.empty
  | Succ fewer => (doubledMap fewer).insert 1 turns

theorem split ∀ (b: Bool) (n: Nat)
    (h: doubledMap SIZE = (if b then doubledMap n else Map.empty)):
    b = True := cases
";

/// How many keys are put in, and the most steps it may take. With eight it
/// still runs out: its proof just fits what is read back whole.
const SIZES: [(u32, u64); 11] = [
    (1, 1_000_000),
    (2, 1_000_000),
    (3, 1_000_000),
    (4, 2_000_000),
    (5, 4_000_000),
    (6, 12_000_000),
    (7, 45_000_000),
    // 10 M each, and 16 M, 12 M, 12 M and 12 M before.
    (9, 11_500_000),
    (10, 11_500_000),
    (11, 11_500_000),
    (12, 11_500_000),
];

#[test]
fn cases_on_a_map_with_a_long_proof_reads_it_a_few_times() {
    let results = stitchwort_driver::driver::par_map(STACK, &[SIZES], |sizes| {
        (sizes.iter())
            .map(|(size, limit)| {
                let mut session = Session::for_stack(STACK);
                // So that the library is checked before the steps are counted.
                let warm = (PROGRAM.replace("doubledMap", "warmMap")).replace("split", "warm");
                let warmed = session.load("warm_up.sw", &warm.replace("SIZE", "1"));
                assert!(warmed.is_ok(), "the smallest doesn't check");
                let before = session.elab.kernel.machine.budget.total_work();
                let loaded = session.load("split.sw", &PROGRAM.replace("SIZE", &size.to_string()));
                let steps = session.elab.kernel.machine.budget.total_work() - before;
                let said = loaded.err().map(|ds| format!("{ds:?}"));
                (*size, *limit, steps, said)
            })
            .collect::<Vec<_>>()
    });
    for (size, limit, steps, said) in results.into_iter().flatten() {
        println!("{size} keys put in: {steps} steps");
        assert_eq!(said, None, "with {size} keys put in");
        assert!(
            steps < limit,
            "with {size} keys put in it took {steps} steps, over {limit}"
        );
    }
}
