//! The cost model's in-place verdicts against the machine's copy count
//! (SW-7287). `consume.rs` decides which array changes copy, and the derived
//! `f.time`, W-ARRAY-COPY and the cost audit all read that verdict; nothing
//! else checks it against what the runtime does (`reference.rs`: "the
//! machine's copy count's to check"). The probe programs are in
//! `copy_model/copy_model.sw`, which says how each case is built.
//!
//! Native code's copies for the same probes are checked against the
//! machine's in `crates/native/tests/it/copy_model.rs` (`run --profile` has
//! no native copy counter).
//!
//! Run it after a change to `consume.rs`, `opt.rs` or `time.rs`.

use std::path::Path;
use std::process::Command;

use crate::common::Temporary;
use crate::library::{FRESH, Fresh as _};

const PROBE: &str = include_str!("copy_model/copy_model.sw");

/// Cases where the machine's copies differ from the charge: the case, the
/// copies the machine makes now, and why. The test requires exactly that
/// mismatch, so the fix that closes it fails the test until its row goes.
const KNOWN_GAPS: &[(&str, usize, &str)] = &[
    // Sound but loose: charged an upper bound, 3 copies.
    (
        "threeHeld",
        2,
        "one array held by three arguments of a call, all changed: each is charged a copy, the \
         machine makes two",
    ),
    // The same: the first step copies, and the rest change that copy.
    (
        "stepKept",
        1,
        "a fold's step has one verdict for all its calls: each is charged a copy, however many \
         there are, and the machine makes one",
    ),
    ("stepInline", 1, "as `stepKept`, for a lambda"),
    (
        "stepCopied",
        0,
        "`Array.copy` is charged its two walks, and the machine doesn't count it as a copy",
    ),
    (
        "itemOnly",
        0,
        "an array put in a new one and read out: both the item and what was put in are taken as \
         held",
    ),
    (
        "itemTwiceOnly",
        0,
        "the other item is let go of with the array they were in",
    ),
    (
        "itemReadTwice",
        1,
        "as `itemOnly`, for the last read of the two",
    ),
    (
        "appliedTwoOnly",
        0,
        "the parameters of a lambda applied to several arguments aren't owned",
    ),
    (
        "pipeReadOnly",
        0,
        "the array is read in the lambda, before the change, under its other name",
    ),
    (
        "twiceKept",
        1,
        "a method's two changes are each charged the copy that only the first makes",
    ),
    ("composedKept", 1, "as `twiceKept`, for `>>`"),
    (
        "eachOnly",
        0,
        "an array in a list is charged a copy where it is changed, since no path names it to a \
         caller that shares the list",
    ),
    ("allOnly", 0, "as `eachOnly`, matched out of the list"),
    (
        "ringHeld",
        0,
        "a record that holds the array is handed over beside it and never read: the machine lets \
         go of it before the change, the model takes it as held through the calls",
    ),
    ("eightHeld", 0, "as `ringHeld`"),
    ("twelveHeld", 0, "as `ringHeld`"),
    ("nestedHeld", 0, "as `ringHeld`"),
];

fn stitchwort(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .args(["--color", "never"])
        .current_dir(dir)
        .fresh_output();
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// The probe's `<case> charged N` tests as `(case, N)`, failing if one does
/// not hold (the model charges something else than the probe says).
fn charges(dir: &Path) -> Vec<(String, usize)> {
    let (ok, stdout, stderr) = stitchwort(dir, &["test", FRESH, "probe.sw"]);
    assert!(ok, "the probe's charges don't hold:\n{stdout}\n{stderr}");
    let cases: Vec<(String, usize)> = stdout
        .lines()
        .filter_map(|line| {
            let mut words = line.trim().strip_prefix("✓ ")?.split_whitespace();
            let case = words.next()?;
            (words.next()? == "charged").then_some(())?;
            Some((case.to_string(), words.next()?.parse().ok()?))
        })
        .collect();
    assert!(!cases.is_empty(), "no `charged` tests in:\n{stdout}");
    cases
}

/// The copies `run --machine --profile` counts for `runCase` of the probe,
/// at an array size the optimiser can't know.
fn machine_copies(dir: &Path, case: &str) -> usize {
    let (first, rest) = case.split_at(1);
    let file = format!("{case}.sw");
    std::fs::write(
        dir.join(&file),
        format!(
            "{PROBE}\ndef main(): {{IO}} () :=\n  let args := IO.args()\n  \
             IO.print (if run{}{rest} (size + args.length) then \"ok\" else \"wrong\")\n",
            first.to_uppercase()
        ),
    )
    .expect("write the program");
    let (ok, stdout, stderr) = stitchwort(dir, &["run", "--machine", "--profile", &file]);
    assert!(
        ok && stdout.trim() == "ok",
        "{case} didn't run:\n{stdout}\n{stderr}"
    );
    let line = stderr
        .lines()
        .find_map(|line| line.strip_prefix("array copies: "))
        .unwrap_or_else(|| panic!("no array copies line in:\n{stderr}"));
    if line.starts_with("none") {
        0
    } else {
        line.split_whitespace().next().unwrap().parse().unwrap()
    }
}

/// Copies charged equal copies done, for every probe case, except the known
/// gaps. Run it by name: `copy_model_charges_match_machine_copies`.
#[test]
fn copy_model_charges_match_machine_copies() {
    let folder = Temporary::new("copy-model");
    let dir = &folder.0;
    std::fs::write(dir.join("probe.sw"), PROBE).expect("write the probe");
    let mut wrong = Vec::new();
    for (case, charged) in charges(dir) {
        let done = machine_copies(dir, &case);
        match KNOWN_GAPS.iter().find(|(name, ..)| *name == case) {
            None if done == charged => {}
            None => wrong.push(format!(
                "{case}: the model charges {charged} copies, the machine made {done}"
            )),
            Some((_, known, why)) if done != *known || charged == done => wrong.push(format!(
                "{case}: the model charges {charged} copies and the machine made {done}, \
                 not the {known} of its KNOWN_GAPS row ({why}): update or remove the row"
            )),
            Some(_) => {}
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Where the check warns that a probe case copies an array (`W-ARRAY-COPY`),
/// the case's `f.time` charges a copy: the warning and the charge are the
/// same verdict (SW-8590).
#[test]
fn copy_model_charges_every_copy_it_warns_of() {
    let folder = Temporary::new("copy-model-warnings");
    let dir = &folder.0;
    std::fs::write(dir.join("probe.sw"), PROBE).expect("write the probe");
    let charges = charges(dir);
    let (ok, stdout, stderr) = stitchwort(dir, &["check", FRESH, "--warnings", "probe.sw"]);
    assert!(ok, "the probe doesn't check:\n{stdout}\n{stderr}");
    let lines: Vec<&str> = PROBE.lines().collect();
    let output = format!("{stdout}\n{stderr}");
    let mut warned = 0;
    for warning in output.split("[W-ARRAY-COPY]").skip(1) {
        let place = (warning.split_once("probe.sw:"))
            .and_then(|(_, at)| at.split(':').next()?.parse::<usize>().ok())
            .expect("the warning's line");
        let name = (lines[..place].iter().rev())
            .find_map(|line| line.strip_prefix("def ")?.split([' ', ':']).next())
            .expect("the definition around it");
        if let Some((_, charged)) = charges.iter().find(|(case, _)| case == name) {
            warned += 1;
            assert!(*charged > 0, "{name} is warned of a copy it isn't charged");
        }
    }
    assert!(warned > 10, "only {warned} cases warned of in:\n{output}");
}

/// The probe with unrelated variables in scope in every case: a `Nat`
/// parameter before the case's own and one after it, and a `let` around its
/// body. Without the `run` definitions, which call the cases.
fn beside(cases: &[(String, usize)], before: bool, after: bool, inside: bool) -> String {
    let mut changed = 0;
    let mut out = String::new();
    for item in PROBE.split_inclusive("\n\n") {
        let of = |start: &str| {
            let rest = item.lines().find_map(|line| line.strip_prefix(start))?;
            let (name, _) = rest.split_once(' ')?;
            let name = name.trim_end_matches(".time");
            cases.iter().find(|(case, _)| case == name).map(|_| name)
        };
        if let Some(name) = of("def ") {
            let (head, body) = item.split_once("): Nat :=").expect("one parameter");
            let first = if before { "(unrelated: Nat) " } else { "" };
            let last = if after { " (other: Nat)" } else { "" };
            let head = head.replacen(&format!("def {name} "), &format!("def {name} {first}"), 1);
            out.push_str(&format!("{head}){last}: Nat :="));
            if inside {
                out.push_str("\n  let within := 3\n ");
            }
            if inside && !body.starts_with('\n') {
                // A `match`'s arms go to the right of its new place.
                out.push_str(&body.trim_end().replace('\n', "\n  "));
                out.push_str("\n\n");
            } else {
                out.push_str(body);
            }
            changed += 1;
        } else if item.lines().any(|line| line.starts_with("def run")) {
            out.push('\n');
        } else if let Some((test, call)) = item.split_once(".time ")
            && item.starts_with("test ")
        {
            let (args, rest) = call.split_once(" / size").expect("a case's test");
            let first = if before { "5 " } else { "" };
            let last = if after { " 7" } else { "" };
            out.push_str(&format!("{test}.time {first}{args}{last} / size{rest}"));
        } else {
            out.push_str(item);
        }
    }
    assert_eq!(
        changed,
        cases.len(),
        "a case isn't in the form the probe says"
    );
    out
}

/// A case is charged the same whatever unrelated variables stand beside its
/// array: the analysis reads each variable in its own scope (SW-8590, where
/// `foldRight`'s callback had the array's neighbour read for the array).
#[test]
fn copy_model_charges_dont_depend_on_neighbours() {
    let folder = Temporary::new("copy-model-neighbours");
    let dir = &folder.0;
    std::fs::write(dir.join("probe.sw"), PROBE).expect("write the probe");
    let alone = charges(dir);
    for (before, after, inside) in [
        (true, false, false),
        (false, true, false),
        (false, false, true),
        (true, true, true),
    ] {
        let probe = beside(&alone, before, after, inside);
        std::fs::write(dir.join("probe.sw"), probe).expect("write the probe");
        assert_eq!(charges(dir), alone, "{before} {after} {inside}");
    }
}
