//! What the search for a law that fits costs a proof that is accepted
//! (`check/sibling_law.rs` in the elaborator).

use stitchwort_driver::driver::Session;

/// `seen` is first tried with `t` as the goal has it, and `counted` proves
/// `Rule.Holds` of `Nat`. No law in `Rule` proves a `Rule.Holds`.
const PROGRAM: &str = "\
ability Src (t: Type) where
  next: () → {Src t} t

def natSrc(): {Src Nat} Nat := Src.next()

def total (n: Nat): Nat := match n with
  | 0 => 0
  | Succ m => n + total m

def Rule.Holds (u: Type) (n: Nat): Prop := ∀ (x: u) => x = x

def Seen (u: Type) (n: Nat): Prop := n = n

theorem counted ∀ (n: Nat) (same: total 300 = 45150): Rule.Holds Nat n := x => byComputing

theorem seen ∀ (holds: Rule.Holds t 0) (p: () → {Src t} a) (n: Nat): Seen t n := byComputing
";

/// The steps to check `theorem`, which is right.
fn steps(session: &mut Session, theorem: &str) -> u64 {
    let before = session.elab.kernel.machine.budget.total_work();
    let errors = session.load("theorem.sw", theorem).err();
    assert!(errors.is_none(), "{errors:?}");
    session.elab.kernel.machine.budget.total_work() - before
}

/// An error that a later way gets past, about a proof that is dear to
/// elaborate, whose goal's namespace has no law that could carry it over: the
/// proof isn't elaborated once more for a note (SW-8866).
#[test]
fn a_family_with_no_law_that_fits_costs_nothing() {
    let mut session = Session::new();
    assert!(session.load("program.sw", PROGRAM).is_ok());
    let mut check = |name: &str, goal: &str| {
        let proof = "seen (counted 0 byComputing) natSrc 0";
        steps(
            &mut session,
            &format!("theorem {name}: Seen {goal} 0 := {proof}\n"),
        )
    };
    // The first checks what they use of the library.
    check("first", "Nat");
    let once = check("once", "Nat");
    let twice = check("twice", "Char");
    println!("the first way: {once} steps, the second: {twice}");
    // Twice with nothing searched for, and three times with the proof
    // elaborated again after each of its two errors.
    assert!(
        twice * 2 < once * 5,
        "{twice} steps, and {once} for one way"
    );
}
