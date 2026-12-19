//! The cost model's in-place verdicts against the machine's copy count
//! (SW-7287). `consume.rs` decides which array changes copy, and the derived
//! `f.time`, W-ARRAY-COPY and the cost audit all read that verdict; nothing
//! else checks it against what the runtime does (`reference.rs`: "the
//! machine's copy count's to check"). The probe programs are in
//! `copy_model/copy_model.sw`, which says how each case is built.
//!
//! Run it after a change to `consume.rs`, `opt.rs` or `time.rs`.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const PROBE: &str = include_str!("copy_model/copy_model.sw");

/// Cases where the machine's copies differ from the charge: the case, the
/// copies the machine makes now, and why. The test requires exactly that
/// mismatch, so the fix that closes it fails the test until its row goes.
const KNOWN_GAPS: &[(&str, usize, &str)] = &[
    // Sound but loose: charged a copy the machine no longer makes since
    // SW-7286 took records apart before conditions; SW-7284 tightens the
    // model to match.
    (
        "condNested",
        0,
        "SW-7284: nested field paths are compared as their first field",
    ),
    (
        "condAlias",
        0,
        "SW-7284: a let bound to a field path is not seen as that path",
    ),
    // Sound but loose: charged an upper bound, 2 copies.
    (
        "bothPushed",
        1,
        "the second push of the same option's array is charged a copy, the machine makes one",
    ),
];

fn work_dir() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("copy-model");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    dir
}

fn stitchwort(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .args(["--color", "never"])
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// The probe's `<case> charged N` tests as `(case, N)`, failing if one does
/// not hold (the model charges something else than the probe says).
fn charges(dir: &Path) -> Vec<(String, usize)> {
    let (ok, stdout, stderr) = stitchwort(dir, &["test", "--no-cache", "probe.sw"]);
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
    let dir = work_dir();
    std::fs::write(dir.join("probe.sw"), PROBE).expect("write the probe");
    let mut wrong = Vec::new();
    for (case, charged) in charges(&dir) {
        let done = machine_copies(&dir, &case);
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
