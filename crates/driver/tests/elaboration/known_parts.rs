//! The count of a failing proof's known parts (`STITCHWORT_RETRY_METRICS`,
//! `crates/elab/src/known_parts.rs`, SW-9369): what it says adds up, and it
//! costs no step.

use stitchwort_driver::driver::Session;

const STACK: usize = 64 << 20;

/// Checked first, so that what the library's loading takes is in neither
/// count.
const WARM_UP: &str = "theorem warmUp ∀ (n: Nat) (ok: n ≤ 6): n ≤ 6 := byFacts\n";

/// Checked more than once: `byFacts` fails with more to try.
const WRONG: &str = "theorem both ∀ [a b: Prop] (x: a) (y: b): a ∧ b := byFacts\n\n\
    theorem wrong ∀ (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6):\n    \
    n ≤ 6 ∧ n = 7 := both (byFacts) (byFacts)\n";

/// The steps of checking [`WRONG`], and the lines of the count if `counting`.
fn load(counting: bool) -> (u64, Vec<String>) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            assert!(session.load("warm_up.sw", WARM_UP).is_ok());
            let steps = |s: &Session| {
                let budget = &s.elab.kernel.machine.budget;
                budget.total_work() - budget.aside_work()
            };
            let before = steps(&session);
            if counting {
                stitchwort_elab::metrics::start_counting_parts();
            }
            assert!(session.load("test.sw", WRONG).is_err());
            let lines = stitchwort_elab::metrics::finish_counting_parts();
            (steps(&session) - before, lines)
        })
        .unwrap()
        .join()
        .unwrap()
}

/// The number after `name=` in `line`.
fn number(line: &str, name: &str) -> u64 {
    let (_, rest) = line
        .split_once(&format!(" {name}="))
        .unwrap_or_else(|| panic!("no {name} in {line}"));
    rest.split(' ').next().unwrap().parse().unwrap()
}

#[test]
fn a_pass_s_counts_add_up_and_counting_takes_no_step() {
    let (without, none) = load(false);
    let (with, lines) = load(true);
    assert_eq!((without, none), (with, vec![]));
    let mine: Vec<&String> = (lines.iter()).filter(|l| l.contains(".wrong: ")).collect();
    let passes: Vec<&&String> = mine.iter().filter(|l| l.contains(": pass ")).collect();
    assert!(passes.len() > 1, "{lines:#?}");
    for pass in &passes {
        let parts: u64 = ["proved", "inner_proved", "wrong", "joining"]
            .iter()
            .map(|name| number(pass, name))
            .sum();
        assert_eq!(parts, number(pass, "steps"), "{pass}");
    }
    let total = mine.iter().find(|l| l.contains(": total ")).unwrap();
    for name in ["steps", "proved", "wrong", "joining"] {
        let sum: u64 = passes.iter().map(|pass| number(pass, name)).sum();
        assert_eq!(number(total, name), sum, "{name} in {lines:#?}");
    }
    // A failure that holds under the same rules does where those it read are
    // the same, and that holds under any.
    let left = mine.iter().find(|l| l.contains(": left one_")).unwrap();
    let [same, read, any] = ["one_same", "one_read", "one_any"].map(|name| number(left, name));
    assert!(same >= read && read >= any, "{left}");
}
