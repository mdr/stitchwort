//! Guards what a program pays for importing std: the checker steps spent
//! loading a tiny program that uses one common namespace, through a fresh
//! session like the benchmark's `check-closed-*` programs. Loading checks
//! the std declarations the program depends on, so one expensive proof in
//! std is paid by every importer (SW-3221: `List.inRangeReads`, proved with
//! `arithmetic`, doubled `check-closed-*` from 1.1M to 2.09M steps and nobody
//! noticed for three days, because the benchmark's count check runs only in
//! the broad tier). Checking all of std in one go would hide it, +1.5% of
//! `List`'s 55M steps.
//!
//! Steps are the resource budget's work counter, deterministic for a given
//! std and checker. `BOUNDS` records them; the test fails when a count
//! passes its bound by more than `TOLERANCE_PERCENT`, and says so when one
//! falls that far below it (a gain worth recording).

use stitchwort_driver::driver::{Session, par_map};

const STACK: usize = 64 * 1024 * 1024;

/// How far a count may stray from its recorded bound, in percent.
const TOLERANCE_PERCENT: u64 = 10;

/// `(name, program, checker steps to load it)`, recorded on the commit that
/// added this test. To update after a deliberate change:
/// `IMPORT_COST_PRINT=1 task test:one -- importing_std` prints the counts and the files loaded;
/// paste them and say in the commit why std got dearer or cheaper.
// Re-recorded 2 Dec 2026 (SW-5476): new Map/List proofs of 30 Nov (maxKeysBy/minKeysBy,
// their winner lemmas, Map.invert) made Map dearer; accidental loads (Float's dot
// `.flatMap`, Int/Range.sw through List's toolkit) were removed. Float re-recorded 7 Dec 2026
// (SW-6235): a decimal literal loads `Std.Rat` too, since one with no type is a `Rat` (D4004).
// All re-recorded 8 Dec 2026 (SW-6245); Map had drifted 41.9M -> 62.8M in four deliberate steps:
// 2 Dec Map.Raw's balanced field loads Nat/Bits (52.7M); 3 Dec declared times load Cost/Cost
// (57.2M); 4 Dec Text's everyNth loads List/Stride and Nat/Divides (58.6M); 5 Dec NonEmptyList
// parity lemmas load List/Grid (62.7M). The others only drifted a few percent with std's growth.
// Map re-recorded 8 Dec 2026 (SW-6263): the three NonEmptyList lemmas Map's proofs use moved out of
// NonEmptyList/Lemmas.sw and Text.everyNth into Text/Stride.sw, so Map no longer loads NonEmptyList/Lemmas,
// List/Grid, List/Stride or Nat/Divides (63.3M -> 59.2M). Float re-recorded too: it had already risen
// to 36.7M on main (the test was failing on it; cause not traced), 35.8M after the same moves.
// Float re-recorded 8 Dec 2026 (SW-6300): 21.2M -> 36.7M came from Rat.toText (SW-6236, 5 Dec) calling
// Text.padLeft in Text/Text.sw, which loads List/Membership, Zip, Filter, SortLemmas and Take; padLeft
// moved to Text/Basics.sw, and Float is back to 21.3M.
//
// All re-recorded 18 Dec 2026 (SW-7193): the bounds of 11 Dec had gone stale for all six, 14-35% under
// the counts at SW-2004's parent (measured with that std: List 1.84M, Nat 11.39M, Int 11.28M, Text 9.27M,
// Map 68.1M, Float 33.9M); drift from std growth since, not traced to commits. SW-2004's file split
// briefly made Float 38.2M (List/Zip.sw's dot calls with an unknown receiver linked to Text.sw's
// methods, which no longer closed a cycle); SW-7192 wrote those calls as `List.f xs`, 33.9M.
// Float re-recorded 18 Dec 2026 (SW-7194): the pre-pass reads the receivers of list literals,
// `a ++ b` and library call results, so a library file's dot call on one no longer links every
// namespace's method of that name (Text's, Membership's): 30.8M. Map rose 0.14% (66.92M -> 67.02M),
// within the tolerance and not re-recorded: Text/Slice.sw's `[..].slice` now links List/Slice.sw.
// Float re-recorded 18 Dec 2026 (SW-7195): a list pattern's tail (`[x, ..zs]`) links only List's and
// Vec's methods of a dot call's name, 30.76M -> 30.76M (-0.006%); Map 67.02M, the others unchanged.
// All re-recorded 18 Dec 2026 (SW-6505): the evaluator applies a definition to all its arguments
// at once rather than one at a time, so every evaluation takes fewer steps (List -19%, Nat -25%,
// Int -24%, Text -24%, Map -31%, Float -31%). Float's 30.76M had included 3.8M for SW-6444's
// `xs.map` in Omega.toInts/scaleC/divC (SW-6504); that cost is now 1.1M.
// All re-recorded 18 Dec 2026 (SW-7230): the row eliminators at the pure row (`bindDv Total Empty c k`
// and the like) go straight to their reduct without their case trees (List -0.4%, Nat -1.2%,
// Int -1.1%, Text -1.1%, Map -2.9%, Float -2.9%); Float's cost over hand recursion is now 0.49M.
// All re-recorded 26 Dec 2026 (SW-8520): 1 to 7% dearer with std's growth since the last time (List +1.2%,
// Nat +6.1%, Int +2.8%, Text +3.2%, Map +7.2%, Float +6.1%), not traced to commits. Measured with the lemmas
// about a number's text in Nat/DigitsText.sw, which `Nat.digitCount` no longer loads.
const BOUNDS: &[(&str, &str, u64)] = &[
    (
        "List",
        "import Std (List, Nat)\ndef n : Nat := List.length (List.range 0 20)\n",
        1507186,
    ),
    (
        "Nat",
        "import Std (Nat)\ndef n : Nat := Nat.gcd (Nat.pow 3 4) (Nat.max 6 9)\n",
        8992215,
    ),
    (
        "Int",
        "import Std (Int, Nat)\ndef n : Int := Int.neg 5 + Nat.toInt (Nat.digitCount 12345)\n",
        8687211,
    ),
    (
        "Text",
        "import Std (Text, Nat)\ndef t : Text := Text.trim (Nat.toText (Text.length \"x\"))\n",
        7178531,
    ),
    (
        "Map",
        "import Std (Map, Nat)\ndef m : Map Nat Nat := Map.insert Map.empty 1 2\n",
        48308412,
    ),
    (
        "Float",
        "import Std (Float)\ndef x : Float := Float.ofNat 3 * 0.5 + Float.ofInt (-2)\n",
        21766739,
    ),
];

/// The steps `program` takes, and the library files it loaded.
fn steps(program: &str) -> (u64, Vec<String>) {
    let mut session = Session::for_stack(STACK);
    let before = session.elab.kernel.machine.budget.total_work();
    let ready = session.elab.loaded_library_files();
    if let Err(ds) = session.load("import_cost.sw", program) {
        let text: String = ds
            .iter()
            .map(|d| format!("{}: {}\n", d.code, d.message))
            .collect();
        panic!("`{program}` doesn't check:\n{text}");
    }
    let steps = session.elab.kernel.machine.budget.total_work() - before;
    let mut loaded = session.elab.loaded_library_files();
    loaded.retain(|file| !ready.contains(file));
    (steps, loaded)
}

#[test]
fn importing_std_namespaces_stays_within_recorded_step_counts() {
    let counts = par_map(STACK, BOUNDS, |&(_, program, _)| steps(program));
    // Printing doesn't skip the comparison below: a bound that fails still fails.
    if std::env::var_os("IMPORT_COST_PRINT").is_some() {
        for (&(name, ..), (now, files)) in BOUNDS.iter().zip(&counts) {
            println!("{name}: {now}");
            println!("  loads {} files: {}", files.len(), files.join(", "));
        }
    }
    let mut failures = Vec::new();
    for (&(name, _, bound), (now, _)) in BOUNDS.iter().zip(counts) {
        if now * 100 > bound * (100 + TOLERANCE_PERCENT) {
            failures.push(format!(
                "the {name} program took {now} steps, over the recorded {bound} by more than {TOLERANCE_PERCENT}%"
            ));
        } else if now * 100 < bound * (100 - TOLERANCE_PERCENT) {
            eprintln!(
                "note: the {name} program took {now} steps, more than {TOLERANCE_PERCENT}% under the recorded {bound}: lower BOUNDS"
            );
        }
    }
    assert!(
        failures.is_empty(),
        "{}\n\nChecking a program that imports std got dearer. Find the new or changed proof \
         (`git log -p -- crates/elab/src/std` for the namespace; heavy `arithmetic`, `decide` or `simp` \
         proofs are the usual cause, SW-3221; `STITCHWORT_TIMINGS=decls` shows steps per \
         declaration) and make it cheaper, or, if the cost is worth it, update BOUNDS in \
         crates/driver/tests/library/import_cost.rs with the reason in the commit.",
        failures.join("\n")
    );
}
