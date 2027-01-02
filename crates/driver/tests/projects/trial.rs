//! The trial check of edits (docs/proposals/refactoring.md §3.1): a small
//! project of two namespaces, one using the other, edited by hand-made
//! renames.

use std::collections::{BTreeMap, BTreeSet};

use stitchwort_core::hash::ContentHash;
use stitchwort_driver::check_cache::CheckCache;
use stitchwort_driver::declhash::{self, DeclHash, DeclKind};
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::live::{
    Edit, LiveProject, Place, Problems, Progress, Promise, Refusal, Trial, TrialOutcome,
    answers_from, apply_edits,
};
use stitchwort_driver::nav::{Range, index_data};
use stitchwort_driver::parallel::{AheadJobs, fill_ahead};
use stitchwort_driver::rename::{self, RenameError, Target};

use crate::temp_folder::TempFolder;

const STACK: usize = 16 * 1024 * 1024;

const SHOP: &str = "\
namespace Shop

def limit: Nat := 100

def cap (n: Nat): Nat := n + limit

def step (count: Nat): Nat :=
  let next := count + 1
  next * 2
";

const REPORT: &str = "\
namespace Shop.Report

import Shop (cap, step)

def report: Nat := cap (step 3)

test \"report\" := report == 108
";

fn project() -> LiveProject {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files = BTreeMap::from([
        ("src/shop.sw".to_string(), SHOP.to_string()),
        ("src/report.sw".to_string(), REPORT.to_string()),
    ]);
    let mut live = LiveProject::new(session, "shop", Some("sources: [src]\n".to_string()), files);
    finish(&mut live);
    live
}

fn finish(live: &mut LiveProject) {
    while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
}

/// The range of the `nth` (from 0) `word` in the file's text, on one line.
fn at(text: &str, word: &str, nth: usize) -> Range {
    let start = text.match_indices(word).nth(nth).expect("the word").0;
    let line = text[..start].matches('\n').count() as u32;
    let column = (start - text[..start].rfind('\n').map_or(0, |i| i + 1)) as u32;
    [line, column, line, column + word.len() as u32]
}

fn edit(path: &str, range: Range, new_text: &str) -> Edit {
    Edit {
        place: Place::Program(path.to_string()),
        range,
        new_text: new_text.to_string(),
    }
}

fn same_meaning() -> Promise {
    Promise::SameMeaning {
        renames: BTreeMap::new(),
    }
}

fn checked(outcome: TrialOutcome) -> Trial {
    match outcome {
        TrialOutcome::Checked(trial) => trial,
        TrialOutcome::Refused(refusals) => panic!("refused: {refusals:?}"),
    }
}

fn run<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    with_stack(STACK, f)
}

#[test]
fn a_rename_of_a_local_passes_and_is_kept() {
    run(|| {
        let mut live = project();
        let edits = [
            edit("src/shop.sw", at(SHOP, "next", 0), "after"),
            edit("src/shop.sw", at(SHOP, "next", 1), "after"),
        ];
        let trial = checked(live.trial(&edits, &same_meaning()).unwrap());
        assert_eq!(trial.problems, Problems::default());
        live.keep(trial);
        assert!(!live.pending(), "kept as checked");
        assert!(
            live.text("src/shop.sw")
                .unwrap()
                .contains("let after := count + 1")
        );
    });
}

#[test]
fn a_rename_of_a_function_passes_through_the_rename_map() {
    run(|| {
        let mut live = project();
        let edits = [
            edit("src/shop.sw", at(SHOP, "step", 0), "advance"),
            edit("src/report.sw", at(REPORT, "step", 0), "advance"),
            edit("src/report.sw", at(REPORT, "step", 1), "advance"),
        ];
        let promise = Promise::SameMeaning {
            renames: BTreeMap::from([("Shop.step".to_string(), "Shop.advance".to_string())]),
        };
        let trial = checked(live.trial(&edits, &promise).unwrap());
        assert_eq!(trial.problems, Problems::default());
        // Without the map, the function counts as gone and a new one come.
        live.restore(trial).unwrap();
        let trial = checked(live.trial(&edits, &same_meaning()).unwrap());
        assert!(!trial.problems.changed.is_empty());
        live.restore(trial).unwrap();
    });
}

/// A namespace that uses neither `Shop` nor anything that does.
const OTHER: &str = "\
namespace Other

def other (xs: List Nat): Nat := xs.length
";

/// A namespace using `Shop.Report`, so `Shop` only through it.
const SUMMARY: &str = "\
namespace Shop.Summary

import Shop.Report (report)

def summary: Nat := report + 1
";

/// The project above with `Other` and `Shop.Summary`, not checked yet.
fn wider_project() -> LiveProject {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files = BTreeMap::from([
        ("src/shop.sw".to_string(), SHOP.to_string()),
        ("src/report.sw".to_string(), REPORT.to_string()),
        ("src/other.sw".to_string(), OTHER.to_string()),
        ("src/summary.sw".to_string(), SUMMARY.to_string()),
    ]);
    LiveProject::new(session, "shop", Some("sources: [src]\n".to_string()), files)
}

/// A rename checks the namespace declaring the name and those that use it,
/// not the rest of the project (SW-5276).
#[test]
fn a_rename_checks_only_what_it_can_change() {
    run(|| {
        let mut live = wider_project();
        let target = Target::Name("Shop.step".to_string());
        let plan = live
            .rename_plan_scoped(&target, "advance")
            .unwrap()
            .unwrap();
        assert_eq!(plan.edits.len(), 3, "{:?}", plan.edits);
        assert_eq!(live.order(), ["Shop", "Shop.Report", "Shop.Summary"]);
        let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
        assert_eq!(trial.problems, Problems::default());
        assert_eq!(live.order(), ["Shop", "Shop.Report", "Shop.Summary"]);
    });
}

/// A rename asked at a use of a name declared in a namespace the file
/// uses: what else uses that namespace is checked too (SW-5276).
#[test]
fn a_rename_at_a_use_widens_to_the_declaring_namespace() {
    run(|| {
        let mut live = wider_project();
        let [line, column, ..] = at(REPORT, "step", 1);
        let target = Target::At {
            path: "src/report.sw".to_string(),
            line,
            column,
        };
        let plan = live
            .rename_plan_scoped(&target, "advance")
            .unwrap()
            .unwrap();
        assert_eq!(plan.name, "Shop.step");
        assert_eq!(plan.edits.len(), 3, "{:?}", plan.edits);
        assert!(!live.order().contains(&"Other".to_string()));
    });
}

/// A doc link names a declaration of a namespace its file doesn't use:
/// the file is checked too, and its link renamed (SW-5276).
#[test]
fn a_doc_link_outside_what_uses_the_name_is_renamed() {
    run(|| {
        let mut live = wider_project();
        let linked = OTHER.replace("def other", "--| Unlike [`Shop.step`], counts.\ndef other");
        live.set_text("src/other.sw", Some(linked));
        let target = Target::Name("Shop.step".to_string());
        let plan = live
            .rename_plan_scoped(&target, "advance")
            .unwrap()
            .unwrap();
        assert!(
            plan.edits
                .iter()
                .any(|e| e.place == Place::Program("src/other.sw".to_string())),
            "{:?}",
            plan.edits
        );
        assert!(live.order().contains(&"Other".to_string()));
    });
}

/// A library name is refused as one from the library's index, without
/// checking the namespaces that use it (SW-5289).
#[test]
fn a_rename_of_a_library_name_is_still_refused_as_one() {
    run(|| {
        let mut live = wider_project();
        let target = Target::Name("Std.List.length".to_string());
        let refused = live.rename_plan_scoped(&target, "count").unwrap();
        assert_eq!(
            refused.unwrap_err(),
            RenameError::Library("Std.List.length".to_string())
        );
        assert!(!live.order().contains(&"Other".to_string()));
    });
}

/// A name no namespace declares is refused once the namespaces that could
/// declare it are checked, not after a check of the whole project: a
/// rename asked again after it was done took a minute on `aoc/` (SW-5289).
#[test]
fn a_name_not_declared_is_refused_without_checking_the_rest() {
    run(|| {
        let mut live = wider_project();
        let target = Target::Name("Shop.gone".to_string());
        let refused = live.rename_plan_scoped(&target, "advance").unwrap();
        assert_eq!(
            refused.unwrap_err(),
            RenameError::NoSuchName("Shop.gone".to_string())
        );
        assert!(!live.order().contains(&"Other".to_string()));
        let target = Target::Name("Nowhere.gone".to_string());
        let refused = live.rename_plan_scoped(&target, "advance").unwrap();
        assert_eq!(
            refused.unwrap_err(),
            RenameError::NoSuchName("Nowhere.gone".to_string())
        );
        assert!(!live.order().contains(&"Other".to_string()));
    });
}

/// The command line's rename records navigation for the project's files
/// only: the library's files load from the entries a session without
/// navigation (`check`'s) writes, not `+nav` ones, and a use of a library
/// name still finds its declaration there (SW-5289).
#[test]
fn a_rename_reads_the_library_entries_check_writes() {
    run(|| {
        // `Option.getOr` is a library file's, not the core's.
        let program = "def total (o: Option Nat): Nat := o.getOr 0\n";
        let text = format!("namespace Other\n\n{program}");
        // A folder of its own: the tests' shared one holds `+nav` entries too.
        let cache = TempFolder::new("stitchwort-rename-library-entries");
        let mut plain = Session::for_stack(STACK);
        plain.use_check_cache(&cache);
        plain.load("plain.sw", program).expect("checks");
        let mut session = Session::navigable_for_stack(STACK);
        session.elab.navigate_project_only();
        session.use_check_cache(&cache);
        let files = BTreeMap::from([("src/other.sw".to_string(), text.clone())]);
        let mut live = LiveProject::new_loading_on_demand(
            session,
            "other",
            Some("sources: [src]\n".to_string()),
            files,
        );
        let [line, column, ..] = at(&text, "getOr", 0);
        let target = Target::At {
            path: "src/other.sw".to_string(),
            line,
            column,
        };
        let refused = live.rename_plan_scoped(&target, "count").unwrap();
        assert!(
            matches!(refused, Err(RenameError::Library(_))),
            "{refused:?}"
        );
        let stats = live.check_cache_stats();
        assert!(stats.hits > 0, "{stats:?}");
        assert_eq!(stats.misses, 0, "{stats:?}");
    });
}

/// `count` namespaces using `Shop.step`, by path.
fn users(count: usize) -> Vec<(String, String)> {
    (0..count)
        .map(|k| {
            let text = format!(
                "namespace Shop.Use{k}\n\nimport Shop (step)\n\ndef use{k}: Nat := step {k}\n"
            );
            (format!("src/use{k}.sw"), text)
        })
        .collect()
}

/// A rename whose checks fill the check cache in parallel first
/// ([`LiveProject::fill_ahead_with`]) finds and reports what one checked a
/// namespace at a time does, before the edit and after it: here a clean
/// rename and one whose new name clashes in a namespace using it, which
/// the fill leaves to the steps (SW-5302).
#[test]
fn a_rename_filled_in_parallel_finds_what_a_serial_one_does() {
    run(|| {
        for new in ["advance", "report"] {
            let outcome = |parallel: bool| {
                // A folder of its own for each run, so each starts cold.
                let cache =
                    TempFolder::new(&format!("stitchwort-parallel-rename-{new}-{parallel}"));
                let make_session = |stack: usize| {
                    let mut session = Session::navigable_for_stack(stack);
                    session.elab.navigate_project_only();
                    session
                };
                let mut session = make_session(STACK);
                session.use_check_cache(&cache);
                let mut files = BTreeMap::from([
                    ("src/shop.sw".to_string(), SHOP.to_string()),
                    ("src/report.sw".to_string(), REPORT.to_string()),
                    ("src/other.sw".to_string(), OTHER.to_string()),
                    ("src/summary.sw".to_string(), SUMMARY.to_string()),
                ]);
                // Enough users of `Shop` for a fill (six).
                files.extend(users(6));
                let mut live = LiveProject::new_loading_on_demand(
                    session,
                    "shop",
                    Some("sources: [src]\n".to_string()),
                    files,
                );
                if parallel {
                    let dir = cache.clone();
                    live.fill_ahead_with(Some(fill_ahead(AheadJobs {
                        count: 4,
                        stack: STACK,
                        make_session: Box::new(make_session),
                        make_store: Box::new(move || std::rc::Rc::new(CheckCache::at(&dir))),
                        free_sessions: true,
                    })));
                }
                let target = Target::Name("Shop.step".to_string());
                let plan = live.rename_plan_scoped(&target, new).unwrap().unwrap();
                let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
                let answers = format!("{:?}", live.answers());
                let found = (
                    plan.edits,
                    trial.problems,
                    live.order(),
                    live.declaration_hashes(),
                    answers,
                );
                let filled: usize = live.fills().iter().map(|f| f.filled).sum();
                let replayed = live.check_cache_stats().namespace_hits;
                (found, filled, replayed)
            };
            let (serial, none, replayed_serial) = outcome(false);
            let (parallel, filled, replayed) = outcome(true);
            assert_eq!(none, 0);
            // The steps found the entries the fill wrote.
            assert!(replayed > replayed_serial, "{replayed} {replayed_serial}");
            // The users, `Shop.Report` and `Shop.Summary` before the edit;
            // after it, the users, and the other two when `Shop.Report`
            // checks.
            assert!(filled >= 14, "{new}: {filled} filled");
            assert_eq!(serial.1.is_empty(), new == "advance", "{:?}", serial.1);
            assert!(serial == parallel, "{new}:\n{serial:#?}\n{parallel:#?}");
        }
    });
}

/// Read from a scan's sketches, the files outside a rename's scope aren't
/// parsed, and the rename finds and reports what it does when every file
/// is: here a clean rename and one whose new name is taken (SW-5289).
#[test]
fn a_rename_from_a_scan_finds_what_one_from_parsed_files_does() {
    run(|| {
        let files: Vec<(String, String)> = [
            ("src/shop.sw", SHOP),
            ("src/report.sw", REPORT),
            ("src/other.sw", OTHER),
            ("src/summary.sw", SUMMARY),
        ]
        .iter()
        .map(|(p, t)| (p.to_string(), t.to_string()))
        .collect();
        let scan = stitchwort_driver::project::Scan::new(files, STACK, "shop", None);
        for new in ["advance", "cap"] {
            let target = Target::Name("Shop.step".to_string());
            let outcome = |scanned: bool| {
                let mut live = wider_project();
                if scanned {
                    live.use_scan(&scan);
                }
                let plan = live.rename_plan_scoped(&target, new).unwrap().unwrap();
                let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
                (plan.edits, trial.problems, live.order())
            };
            let scanned = outcome(true);
            assert_eq!(scanned, outcome(false));
            assert_eq!(scanned.1.is_empty(), new == "advance", "{:?}", scanned.1);
        }
    });
}

#[test]
fn a_new_error_is_a_problem() {
    run(|| {
        let mut live = project();
        // The binder renamed, its use left behind.
        let edits = [edit("src/shop.sw", at(SHOP, "next", 0), "after")];
        let trial = checked(live.trial(&edits, &same_meaning()).unwrap());
        let problems = &trial.problems;
        assert_eq!(problems.diagnostics.len(), 1, "{problems:?}");
        let error = &problems.diagnostics[0];
        assert_eq!(error.code, "E-UNKNOWN-NAME");
        assert_eq!(error.path, "src/shop.sw");
        assert_eq!(error.declaration.as_deref(), Some("step"));
        assert_eq!(error.range, at(SHOP, "next", 1));
        let words = problems.describe("renaming `next` to `after`");
        assert!(
            words[0].starts_with(
                "renaming `next` to `after` would cause an error in `step` (src/shop.sw, line 9): "
            ),
            "{words:?}"
        );
        live.restore(trial).unwrap();
    });
}

#[test]
fn a_silent_change_of_meaning_is_a_problem() {
    run(|| {
        let mut live = project();
        // `n` renamed to `limit`: the use of the global `limit` now means
        // the parameter. Everything still checks.
        let edits = [
            edit("src/shop.sw", at(SHOP, "n", 1), "limit"),
            edit("src/shop.sw", at(SHOP, "n +", 0), "limit +"),
        ];
        assert_eq!(
            &SHOP[..SHOP.find("n +").unwrap()],
            &SHOP[..SHOP.match_indices("n").nth(2).unwrap().0],
            "the edits are of `cap`'s parameter and its use"
        );
        let trial = checked(live.trial(&edits, &same_meaning()).unwrap());
        let problems = &trial.problems;
        assert!(problems.diagnostics.is_empty(), "{problems:?}");
        let first = &problems.changed[0];
        assert_eq!(first.name, "cap");
        assert_eq!(first.namespace, "Shop");
        assert_eq!(first.uses, None);
        assert_eq!(first.path.as_deref(), Some("src/shop.sw"));
        assert_eq!(first.range, Some(at(SHOP, "cap", 0)));
        // `report` changes only because `cap` did.
        let report = (problems.changed.iter())
            .find(|c| c.name == "report")
            .expect("report changes too");
        assert_eq!(report.uses.as_deref(), Some("Shop.cap"));
        let words = problems.describe("renaming `n` to `limit`");
        assert_eq!(
            words[0],
            "renaming `n` to `limit` would change what `cap` means (src/shop.sw, line 5)"
        );
        live.restore(trial).unwrap();
    });
}

#[test]
fn a_file_that_does_not_parse_is_refused() {
    run(|| {
        let mut live = project();
        let broken = format!("{REPORT}\ndef broken: Nat :=\n");
        live.set_text("src/report.sw", Some(broken));
        finish(&mut live);
        let edits = [edit("src/shop.sw", at(SHOP, "next", 0), "after")];
        let TrialOutcome::Refused(refusals) = live.trial(&edits, &same_meaning()).unwrap() else {
            panic!("checked");
        };
        assert!(
            matches!(&refusals[..], [Refusal::Unparsed { path, .. }] if path == "src/report.sw"),
            "{refusals:?}"
        );
        assert_eq!(
            refusals[0].describe("renaming `next` to `after`"),
            "can't check renaming `next` to `after`: `src/report.sw` doesn't parse (line 9)"
        );
        assert_eq!(live.text("src/shop.sw"), Some(SHOP), "nothing applied");
    });
}

#[test]
fn other_edits_that_cannot_be_checked_are_refused() {
    run(|| {
        let mut live = project();
        let library = Edit {
            place: Place::Library("List.sw".to_string()),
            range: [0, 0, 0, 1],
            new_text: String::new(),
        };
        let refused = |live: &mut LiveProject, edits: &[Edit]| match live
            .trial(edits, &same_meaning())
            .unwrap()
        {
            TrialOutcome::Refused(refusals) => refusals,
            TrialOutcome::Checked(_) => panic!("checked"),
        };
        assert!(matches!(
            &refused(&mut live, &[library])[..],
            [Refusal::Library { .. }]
        ));
        let past_the_end = edit("src/shop.sw", [2, 0, 2, 200], "x");
        assert!(matches!(
            &refused(&mut live, &[past_the_end])[..],
            [Refusal::BadEdit { .. }]
        ));
        live.set_text("src/shop.sw", Some(format!("{SHOP}\n")));
        assert_eq!(
            refused(&mut live, &[edit("src/shop.sw", at(SHOP, "next", 0), "x")]),
            [Refusal::NotChecked]
        );
    });
}

#[test]
fn restore_gives_back_the_answers_from_before() {
    run(|| {
        let mut live = project();
        // The first answers include the library's; compare later ones.
        live.answers();
        let before = format!("{:?}", live.answers());
        let edits = [edit("src/shop.sw", at(SHOP, "next", 0), "after")];
        let trial = checked(live.trial(&edits, &same_meaning()).unwrap());
        assert!(!trial.problems.is_empty());
        assert!(before.contains("next"));
        live.restore(trial).unwrap();
        assert!(!live.pending());
        assert_eq!(live.text("src/shop.sw"), Some(SHOP));
        assert_eq!(format!("{:?}", live.answers()), before);
    });
}

/// How long trials take on the AoC project (docs/proposals/refactoring.md
/// §3.1): a rename of a local inside a day, and the same kind of rename in
/// `Aoc.Common`, which most days use. Not part of any tier; run it by hand:
/// `task test:one -- --run-ignored only --no-capture trial_timings_on_aoc`.
/// `AOC_TRIAL_KEEP=src/Aoc/Common,src/Aoc/Year2021` (the default) keeps only
/// the files under those folders, so that the first check, which isn't
/// what is measured, stays short; empty keeps the whole project. The
/// project's namespaces go through a check cache in `AOC_TRIAL_CACHE` (a
/// folder of the system's temporary one by default), as in the editor.
#[test]
#[ignore = "a measurement, by hand"]
fn trial_timings_on_aoc() {
    use std::time::Instant;
    use stitchwort_driver::project::{DiskFiles, Files};

    const AOC_STACK: usize = 64 * 1024 * 1024;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let keep = std::env::var("AOC_TRIAL_KEEP")
        .unwrap_or_else(|_| "src/Aoc/Common,src/Aoc/Year2021".to_string());
    let keep: Vec<&str> = keep.split(',').filter(|k| !k.is_empty()).collect();
    let cache = std::env::var("AOC_TRIAL_CACHE")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|_| std::env::temp_dir().join("stitchwort-aoc-trial"));
    let mut files = BTreeMap::new();
    let mut dirs = vec![root.join("src")];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "sw") {
                let relative = path
                    .strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .to_string();
                if keep.is_empty() || keep.iter().any(|k| relative.starts_with(k)) {
                    files.insert(relative, std::fs::read_to_string(&path).unwrap());
                }
            }
        }
    }
    let day = "src/Aoc/Year2021/Day05/Day05.sw";
    let common = "src/Aoc/Common/Range.sw";
    let (day_text, common_text) = (files[day].clone(), files[common].clone());
    let config = std::fs::read_to_string(root.join("stitchwort.yaml")).ok();
    let count = files.len();
    with_stack(AOC_STACK, move || {
        let mut session = Session::navigable_for_stack(AOC_STACK);
        session.use_check_cache(&cache);
        session.include_from(DiskFiles { root: root.clone() }.include_files().unwrap());
        let started = Instant::now();
        let mut live = LiveProject::new(session, "aoc", config, files);
        finish(&mut live);
        eprintln!(
            "first check: {count} files, {} namespaces, {:.1?}",
            live.order().len(),
            started.elapsed()
        );
        // `lines` in `main`: its binder and two uses.
        let local: Vec<Edit> = (0..3)
            .map(|n| edit(day, at(&day_text, "lines", n), "vents"))
            .collect();
        // `range` in `Range.size`, the parameter and its two uses.
        let size = common_text.find("def Range.size").unwrap();
        let line = common_text[..size].matches('\n').count() as u32;
        let size_line = common_text[size..].lines().next().unwrap();
        let in_common: Vec<Edit> = size_line
            .match_indices("range")
            .map(|(i, _)| edit(common, [line, i as u32, line, i as u32 + 5], "span"))
            .collect();
        for (what, edits) in [
            ("a local in a day", local),
            ("a local in Aoc.Common", in_common),
        ] {
            let started = Instant::now();
            let trial = checked(live.trial(&edits, &same_meaning()).unwrap());
            let tried = started.elapsed();
            let problems = trial.problems.describe(what);
            let started = Instant::now();
            live.restore(trial).unwrap();
            eprintln!(
                "{what} ({} edits): trial {tried:.1?}, restore {:.1?}, problems {problems:?}",
                edits.len(),
                started.elapsed()
            );
        }
    });
}

const LAWS: &str = "\
namespace Laws

import Std (Nat)

def limit: Nat := 100

def twice (n: Nat): Nat := n + n

theorem addZ: ∀ (n: Nat) => n + 0 = n := Nat.addZero

theorem again: ∀ (n: Nat) => n + 0 = n := n => Nat.addZero n

theorem viaAddZ: ∀ (n: Nat) => n + 0 = n := addZ
";

fn laws() -> LiveProject {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files = BTreeMap::from([("src/laws.sw".to_string(), LAWS.to_string())]);
    let mut live = LiveProject::new(session, "laws", Some("sources: [src]\n".to_string()), files);
    finish(&mut live);
    live
}

fn same_statement() -> Promise {
    Promise::SameStatement {
        renames: BTreeMap::new(),
    }
}

/// An edit of the whole of the line starting with `start`.
fn line_edit(start: &str, new_line: &str) -> Edit {
    let from = LAWS.find(start).expect("the line");
    let line = LAWS[..from].matches('\n').count() as u32;
    let width = LAWS[from..].lines().next().unwrap().encode_utf16().count() as u32;
    edit("src/laws.sw", [line, 0, line, width], new_line)
}

/// The statement moved before the colon and the proof applied to it: the
/// same theorem, another proof term (docs/proposals/theorem-binders.md §7).
fn eta_edit() -> Edit {
    line_edit(
        "theorem addZ",
        "theorem addZ (n: Nat): n + 0 = n := Nat.addZero n",
    )
}

#[test]
fn edits_that_keep_meaning_pass_both_promises() {
    run(|| {
        let mut live = laws();
        // A docs comment added and a parameter renamed: no hash moves.
        let edits = [
            line_edit("def twice", "def twice (m: Nat): Nat := m + m"),
            edit("src/laws.sw", [2, 0, 2, 0], "-- Not a doc.\n"),
        ];
        for promise in [same_meaning(), same_statement()] {
            let trial = checked(live.trial(&edits, &promise).unwrap());
            assert_eq!(trial.problems, Problems::default());
            assert!(trial.proofs_changed.is_empty());
            live.restore(trial).unwrap();
        }
    });
}

#[test]
fn a_changed_definition_body_is_refused_by_both_promises() {
    run(|| {
        let mut live = laws();
        let edits = [line_edit("def limit", "def limit: Nat := 101")];
        for promise in [same_meaning(), same_statement()] {
            let trial = checked(live.trial(&edits, &promise).unwrap());
            let names: Vec<&str> = trial
                .problems
                .changed
                .iter()
                .map(|c| c.name.as_str())
                .collect();
            assert_eq!(names, ["limit"], "{:?}", trial.problems);
            live.restore(trial).unwrap();
        }
    });
}

#[test]
fn a_changed_statement_is_refused_by_the_statement_promise() {
    run(|| {
        let mut live = laws();
        let edits = [line_edit(
            "theorem addZ",
            "theorem addZ: ∀ (n: Nat) => 0 + n = n := n => arithmetic",
        )];
        let trial = checked(live.trial(&edits, &same_statement()).unwrap());
        let names: Vec<&str> = trial
            .problems
            .changed
            .iter()
            .map(|c| c.name.as_str())
            .collect();
        assert!(names.contains(&"addZ"), "{:?}", trial.problems);
        live.restore(trial).unwrap();
    });
}

#[test]
fn an_eta_change_of_a_proof_keeps_the_statement_not_the_meaning() {
    run(|| {
        let mut live = laws();
        let edits = [eta_edit()];

        let trial = checked(live.trial(&edits, &same_meaning()).unwrap());
        let changed: Vec<&str> = trial
            .problems
            .changed
            .iter()
            .map(|c| c.name.as_str())
            .collect();
        assert_eq!(changed, ["addZ"], "{:?}", trial.problems);
        live.restore(trial).unwrap();

        // A theorem is referred to by its statement (rule I), so `again`'s
        // hash doesn't move with `addZ`'s proof; the statement held.
        let trial = checked(live.trial(&edits, &same_statement()).unwrap());
        assert_eq!(trial.problems, Problems::default());
        assert_eq!(trial.proofs_changed, ["Laws.addZ"]);
        live.keep(trial);
        assert!(live.text("src/laws.sw").unwrap().contains("Nat.addZero n"));
    });
}

#[test]
fn the_project_lists_its_declarations_hashes() {
    run(|| {
        let live = laws();
        let hashes = live.declaration_hashes();
        let find = |name: &str| hashes.iter().find(|d| d.name == name).expect(name);
        assert_eq!(find("Laws.limit").kind, DeclKind::Def);
        assert_eq!(find("Laws.addZ").kind, DeclKind::Theorem);
        assert!(find("Laws.addZ").hash.is_some() && find("Laws.addZ").type_hash.is_some());
        // The statement alone: the same for two theorems that state the same.
        assert_eq!(find("Laws.addZ").type_hash, find("Laws.again").type_hash);
        assert_ne!(find("Laws.addZ").hash, find("Laws.again").hash);
        // Rule I: a theorem is cited by its statement, so proofs that differ
        // only in which same-statement theorem they cite hash equal.
        assert_eq!(find("Laws.addZ").hash, find("Laws.viaAddZ").hash);
        let text = declhash::show(find("Laws.limit").hash);
        assert_eq!(declhash::parse_hash(&text), find("Laws.limit").hash);
    });
}

fn hash_of(byte: u8) -> Option<ContentHash> {
    Some(ContentHash([byte; 32]))
}

fn listed(kind: DeclKind, name: &str, hash: u8, ty: u8) -> DeclHash {
    DeclHash {
        kind,
        name: name.to_string(),
        hash: hash_of(hash),
        type_hash: hash_of(ty),
        proofless: None,
        ran_out: false,
        uses: Vec::new(),
        statement_uses: Vec::new(),
    }
}

fn using(mut decl: DeclHash, uses: &[&str]) -> DeclHash {
    decl.uses = uses.iter().map(|u| u.to_string()).collect();
    decl
}

/// Two libraries' hash lists (what `trial-edits --std-dir` compares), by
/// the two promises.
#[test]
fn two_hash_lists_compare_by_the_promise() {
    let before = [
        listed(DeclKind::Def, "Std.f", 1, 10),
        listed(DeclKind::Theorem, "Std.f.ok", 2, 20),
        listed(DeclKind::Theorem, "Std.g.ok", 3, 30),
    ];
    // `f` untouched; `f.ok` has another proof; `g.ok` another statement; a
    // new declaration.
    let after = [
        listed(DeclKind::Def, "Std.f", 1, 10),
        listed(DeclKind::Theorem, "Std.f.ok", 5, 20),
        listed(DeclKind::Theorem, "Std.g.ok", 6, 31),
        listed(DeclKind::Def, "Std.h", 7, 70),
    ];
    let meaning = declhash::compare(&before, &after, &same_meaning());
    let names =
        |d: &declhash::HashDiff| d.changed.iter().map(|c| c.name.clone()).collect::<Vec<_>>();
    assert_eq!(names(&meaning), ["Std.f.ok", "Std.g.ok"]);
    assert_eq!(meaning.added, ["Std.h"]);

    let statement = declhash::compare(&before, &after, &same_statement());
    assert_eq!(names(&statement), ["Std.g.ok"]);
    assert_eq!(statement.proofs_changed, ["Std.f.ok"]);

    // A definition may not move its hash under the statement promise, even
    // with its type hash held.
    let mut moved = after.clone();
    moved[0] = listed(DeclKind::Def, "Std.f", 9, 10);
    let diff = declhash::compare(&before, &moved, &same_statement());
    assert!(names(&diff).contains(&"Std.f".to_string()), "{diff:?}");
}

/// SW-4754: a declaration whose hashes ran out on both sides has no hash on
/// either (`None == None`), and isn't reported unchanged: nothing can be said
/// about its meaning, so every promise lists it as changed, undecided.
#[test]
fn a_declaration_whose_hashes_ran_out_is_not_kept() {
    let ran_out = |name: &str| {
        let mut d = listed(DeclKind::Def, name, 1, 1);
        d.hash = None;
        d.type_hash = None;
        d.ran_out = true;
        d
    };
    let before = [ran_out("Std.f"), listed(DeclKind::Def, "Std.g", 2, 20)];
    let after = [ran_out("Std.f"), listed(DeclKind::Def, "Std.g", 2, 20)];
    for promise in [same_meaning(), same_statement(), proofs_only()] {
        let diff = declhash::compare(&before, &after, &promise);
        let changed: Vec<(&str, bool)> = (diff.changed.iter())
            .map(|c| (c.name.as_str(), c.undecided))
            .collect();
        assert_eq!(changed, [("Std.f", true)], "{promise:?}");
    }
}

/// A definition in a group with a theorem moves when the theorem is
/// re-proved (the group's hash covers every member's body): the comparison
/// names the theorem. A definition that only mentions a re-proved theorem
/// doesn't name it, and what moved only because of another change says so.
#[test]
fn a_moved_definition_names_the_theorem_in_its_group() {
    let before = [
        listed(DeclKind::Def, "Std.f", 1, 10),
        listed(DeclKind::Theorem, "Std.t", 2, 20),
        listed(DeclKind::Def, "Std.t.%match1", 3, 30),
        listed(DeclKind::Def, "Std.d", 4, 40),
        listed(DeclKind::Def, "Std.e", 5, 50),
    ];
    // `f` and `t` are one group: `f` calls `t`, and `t`'s lifted `match`
    // calls `f` back. `d` mentions `t` and moved for its own reasons; `e`
    // mentions `f`.
    let after = [
        using(listed(DeclKind::Def, "Std.f", 6, 10), &["Std.t"]),
        using(
            listed(DeclKind::Theorem, "Std.t", 7, 20),
            &["Std.t.%match1"],
        ),
        using(listed(DeclKind::Def, "Std.t.%match1", 8, 31), &["Std.f"]),
        using(listed(DeclKind::Def, "Std.d", 9, 41), &["Std.t"]),
        using(listed(DeclKind::Def, "Std.e", 10, 50), &["Std.f"]),
    ];
    let diff = declhash::compare(&before, &after, &same_statement());
    let moved: Vec<(&str, Option<&str>, Vec<&str>)> = diff
        .changed
        .iter()
        .map(|c| {
            (
                c.name.as_str(),
                c.uses.as_deref(),
                c.reproved.iter().map(String::as_str).collect(),
            )
        })
        .collect();
    assert_eq!(
        moved,
        [
            ("Std.f", None, vec!["Std.t"]),
            ("Std.d", None, vec![]),
            ("Std.e", Some("Std.f"), vec![]),
        ]
    );
    assert_eq!(declhash::owner("Std.t.%match1"), "Std.t");
}

const PROOFS: &str = "\
namespace Proofs

import Std (Nat)

theorem addZ: ∀ (n: Nat) => n + 0 = n := Nat.addZero

def keep (n: Nat) (same: n + 0 = n): Nat := n

def five: Nat := keep 5 (addZ 5)

def user: Nat := five + 1
";

/// A definition whose body casts into `Nat`, carrying the equation its proof
/// has: the ends are `2 = 3` here.
const CAST: &str = "\
namespace Cast

import Std (Nat)

def castAt (h23: 2 = 3) (h22: 2 = 2): Nat := J (y e => Nat) 5 h23
";

/// A project whose definition's body is a cast into data, so its proof's
/// equation (its ends) is part of the proofless hash.
fn cast() -> LiveProject {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files = BTreeMap::from([("src/cast.sw".to_string(), CAST.to_string())]);
    let mut live = LiveProject::new(session, "cast", Some("sources: [src]\n".to_string()), files);
    finish(&mut live);
    live
}

/// A project whose definitions embed a proof: `five` passes `addZ 5` to a
/// parameter whose type is a proposition.
fn proofs() -> LiveProject {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files = BTreeMap::from([("src/proofs.sw".to_string(), PROOFS.to_string())]);
    let mut live = LiveProject::new(
        session,
        "proofs",
        Some("sources: [src]\n".to_string()),
        files,
    );
    finish(&mut live);
    live
}

fn proofs_only() -> Promise {
    Promise::ProofsOnly {
        renames: BTreeMap::new(),
    }
}

fn proofs_edit(start: &str, new_line: &str) -> Edit {
    let from = PROOFS.find(start).expect("the line");
    let line = PROOFS[..from].matches('\n').count() as u32;
    let width = PROOFS[from..]
        .lines()
        .next()
        .unwrap()
        .encode_utf16()
        .count() as u32;
    edit("src/proofs.sw", [line, 0, line, width], new_line)
}

fn changed_names(trial: &Trial) -> Vec<&str> {
    trial
        .problems
        .changed
        .iter()
        .map(|c| c.name.as_str())
        .collect()
}

/// Changing a proof term a definition embeds directly moves the definition's
/// hash, and its callers': refused by "same statement", accepted by
/// "proofs only", which names the definitions that moved. (Re-proving a
/// theorem it cites doesn't: rule I.)
#[test]
fn an_embedded_proof_that_changes_passes_only_the_proofs_promise() {
    run(|| {
        let mut live = proofs();
        let edits = [proofs_edit(
            "def five",
            "def five: Nat := keep 5 (((n: Nat) => Nat.addZero n) 5)",
        )];
        let trial = checked(live.trial(&edits, &same_statement()).unwrap());
        assert_eq!(
            changed_names(&trial),
            ["five", "user"],
            "{:?}",
            trial.problems
        );
        live.restore(trial).unwrap();

        let trial = checked(live.trial(&edits, &proofs_only()).unwrap());
        assert_eq!(trial.problems, Problems::default());
        assert_eq!(trial.proofs_only, ["Proofs.five", "Proofs.user"]);
        live.restore(trial).unwrap();
    });
}

/// A change to what a definition computes is refused by both promises,
/// even next to a proof that changed with it.
#[test]
fn a_computational_change_fails_both_promises() {
    run(|| {
        let mut live = proofs();
        let edits = [proofs_edit("def five", "def five: Nat := keep 6 (addZ 6)")];
        for promise in [same_statement(), proofs_only()] {
            let trial = checked(live.trial(&edits, &promise).unwrap());
            assert_eq!(
                changed_names(&trial),
                ["five", "user"],
                "{:?}",
                trial.problems
            );
            assert_eq!(trial.problems.changed[1].uses.as_deref(), Some("five"));
            live.restore(trial).unwrap();
        }
    });
}

/// A refused definition says where its old and new terms first differ
/// outside proofs: the argument of a call, not the proof beside it.
#[test]
fn a_refused_body_change_names_the_first_differing_subterm() {
    run(|| {
        let mut live = proofs();
        // Both the argument and the proof beside it changed; only the
        // argument is a difference the proofless hash sees.
        let edits = [proofs_edit("def five", "def five: Nat := keep 6 (addZ 6)")];
        let trial = checked(live.trial(&edits, &proofs_only()).unwrap());
        assert_eq!(
            changed_names(&trial),
            ["five", "user"],
            "{:?}",
            trial.problems
        );
        let five = &trial.problems.changed[0];
        assert_eq!(five.uses, None);
        let difference = five.difference.as_ref().expect("a difference");
        assert_eq!(difference.at, "body, argument 1 of the call to Proofs.keep");
        assert_eq!(difference.old, "5");
        assert_eq!(difference.new, "6");
        // `user` moved only because it uses `five`; its own term agrees.
        assert_eq!(trial.problems.changed[1].difference, None);
        let words = trial.problems.describe("the edit");
        assert!(
            words[0].contains(
                "the first difference is at body, argument 1 of the call to Proofs.keep \
                 (`5` → `6`)"
            ),
            "{words:?}"
        );
        live.restore(trial).unwrap();
    });
}

/// An edit that inserts a definition shifts the ids after it. The old terms
/// are translated to the re-checked environment's ids by name, so the
/// refusal still names the right part with the right names, and a caller
/// whose own term didn't change has no difference.
#[test]
fn a_shifted_id_still_names_the_right_difference() {
    run(|| {
        let mut live = proofs();
        // `added` comes before `five`, so `five` and `user` get new ids;
        // `five`'s body changes too.
        let edits = [proofs_edit(
            "def five",
            "def added: Nat := 7\n\ndef five: Nat := keep 6 (addZ 6)",
        )];
        let trial = checked(live.trial(&edits, &proofs_only()).unwrap());
        let find = |name: &str| trial.problems.changed.iter().find(|c| c.name == name);
        let five = find("five").expect("five changed");
        let difference = five.difference.as_ref().expect("a difference");
        assert_eq!(difference.at, "body, argument 1 of the call to Proofs.keep");
        assert_eq!(difference.old, "5");
        assert_eq!(difference.new, "6");
        // `user` mentions `five`, whose id moved; translating by name
        // leaves its own term unchanged.
        assert_eq!(find("user").expect("user changed").difference, None);
        assert!(find("added").is_some(), "{:?}", trial.problems);
        live.restore(trial).unwrap();
    });
}

/// A cast into data keeps its ends in the proofless hash (SW-4786), so a
/// change to them is refused by the proofs-only promise and located
/// (SW-4797).
#[test]
fn a_refused_cast_names_the_ends_where_it_differs() {
    run(|| {
        let mut live = cast();
        // Both hypotheses are proofs, so only the proof of the `J` changes
        // in the term; its equation changes from `2 = 3` to `2 = 2`.
        let edits = [edit("src/cast.sw", at(CAST, "h23", 1), "h22")];
        let trial = checked(live.trial(&edits, &proofs_only()).unwrap());
        assert_eq!(changed_names(&trial), ["castAt"], "{:?}", trial.problems);
        let difference = trial.problems.changed[0]
            .difference
            .as_ref()
            .expect("a difference");
        assert!(
            difference.at.contains("the equation of the cast"),
            "{difference:?}"
        );
        assert_eq!(difference.old, "3");
        assert_eq!(difference.new, "2");
        live.restore(trial).unwrap();
    });
}

/// A definition whose type changes is refused, even where only a
/// proposition in it changed and its body is the same: its statement says
/// something else.
#[test]
fn a_changed_type_fails_the_proofs_promise() {
    run(|| {
        let mut live = proofs();
        let edits = [
            proofs_edit("def keep", "def keep (n: Nat) (same: n = n): Nat := n"),
            proofs_edit("def five", "def five: Nat := keep 5 byComputing"),
        ];
        let trial = checked(live.trial(&edits, &proofs_only()).unwrap());
        assert_eq!(
            changed_names(&trial),
            ["keep", "five", "user"],
            "{:?}",
            trial.problems
        );
        assert_eq!(trial.problems.changed[0].uses, None);
        assert_eq!(trial.problems.changed[1].uses.as_deref(), Some("keep"));
        live.restore(trial).unwrap();
    });
}

/// The hash without proofs is listed, and is a theorem's statement: two
/// theorems that state the same have the same one. A definition with no
/// proofs in it or in what it mentions has the same hash both ways.
#[test]
fn the_hash_without_proofs_of_a_theorem_is_its_statement() {
    run(|| {
        let live = laws();
        let hashes = live.declaration_hashes();
        let find = |name: &str| hashes.iter().find(|d| d.name == name).expect(name);
        assert!(find("Laws.limit").proofless.is_some());
        assert_eq!(find("Laws.limit").proofless, find("Laws.limit").hash);
        assert_ne!(find("Laws.addZ").proofless, find("Laws.addZ").hash);
        assert_eq!(find("Laws.addZ").proofless, find("Laws.again").proofless);
        assert_ne!(find("Laws.addZ").proofless, find("Laws.twice").proofless);
    });
}

/// Two hash lists under "proofs only": a definition whose hash without
/// proofs held is accepted and listed apart from the theorems; one whose
/// hash without proofs moved is refused; a list without those hashes
/// accepts nothing.
#[test]
fn two_hash_lists_compare_by_the_proofs_promise() {
    let with = |mut d: DeclHash, proofless: u8| {
        d.proofless = hash_of(proofless);
        d
    };
    let before = [
        with(listed(DeclKind::Theorem, "Std.t", 1, 10), 100),
        with(listed(DeclKind::Def, "Std.d", 2, 20), 101),
        with(listed(DeclKind::Def, "Std.e", 3, 30), 102),
        listed(DeclKind::Def, "Std.old", 4, 40),
    ];
    let after = [
        with(listed(DeclKind::Theorem, "Std.t", 5, 10), 100),
        with(listed(DeclKind::Def, "Std.d", 6, 20), 101),
        with(listed(DeclKind::Def, "Std.e", 7, 30), 103),
        listed(DeclKind::Def, "Std.old", 8, 40),
    ];
    let diff = declhash::compare(&before, &after, &proofs_only());
    let names: Vec<&str> = diff.changed.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(names, ["Std.e", "Std.old"]);
    assert_eq!(diff.proofs_changed, ["Std.t"]);
    assert_eq!(diff.proofs_only, ["Std.d"]);
}

const GROUPED: &str = "\
namespace Grouped

import Std (Nat)

def keep (n: Nat) (same: n + 0 = n): Nat := n

def f: Nat → Nat
  | Zero => 0
  | Succ k => keep k (t k)

theorem t (k: Nat): k + 0 = k :=
  let r := f k
  Nat.addZero k

def user: Nat := f 3
";

fn grouped() -> LiveProject {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files = BTreeMap::from([("src/grouped.sw".to_string(), GROUPED.to_string())]);
    let mut live = LiveProject::new(
        session,
        "grouped",
        Some("sources: [src]\n".to_string()),
        files,
    );
    finish(&mut live);
    live
}

/// SW-4781: a theorem in a group with a computing definition is the one
/// case where re-proving a theorem moves another declaration (docs/core.md,
/// "A theorem in a group with a computing definition"): `f` and `t` call
/// each other, so the group's hash covers `t`'s proof, and `f` and its
/// callers move. The trial names `t` where the change starts. (A theorem
/// local to a definition's body is no group member: re-proving it moves
/// nothing.)
#[test]
fn re_proving_a_theorem_in_a_group_moves_its_computing_definition() {
    run(|| {
        let mut live = grouped();
        let from = GROUPED.find("theorem t ").unwrap();
        let line = GROUPED[..from].matches('\n').count() as u32 + 2;
        let edits = [edit(
            "src/grouped.sw",
            [line, 0, line, 15],
            "  ((n: Nat) => Nat.addZero n) k",
        )];
        let trial = checked(live.trial(&edits, &same_statement()).unwrap());
        let changed: Vec<(&str, Option<&str>, &[String])> = trial
            .problems
            .changed
            .iter()
            .map(|c| (c.name.as_str(), c.uses.as_deref(), c.reproved.as_slice()))
            .collect();
        assert_eq!(
            changed,
            [
                ("f", None, &["Grouped.t".to_string()][..]),
                ("user", Some("f"), &[][..]),
            ],
            "{:?}",
            trial.problems
        );
        assert_eq!(trial.proofs_changed, ["Grouped.t"]);
        live.restore(trial).unwrap();
    });
}

/// A data type with a constructor, a record and an ability, used from
/// another namespace.
const SHAPES: &str = "\
namespace Shapes

type Shape =
  | Circle (radius: Nat)
  | Square (side: Nat)

type Pt = { x: Nat, y: Nat }

def area: Shape -> Nat
  | Circle r => 3 * r * r
  | Square s => s * s

ability Ask where
  ask: () -> {Ask} Nat

def twice(): {Ask} Nat := ask() + ask()
";

const DRAWING: &str = "\
namespace Shapes.Drawing

import Shapes (Shape, Circle, Pt, area)

def unit: Nat := area (Circle 1)

def origin: Pt := { x = 0, y = 0 }
";

/// Data types are nominal, so their names, their constructors' and their
/// fields' are hashed (SW-5349): renaming one keeps every hash only through
/// the rename's name map, which puts the old names back while hashing.
#[test]
fn a_rename_of_data_keeps_every_hash_through_the_name_map() {
    run(|| {
        for (name, new) in [
            ("Shapes.Shape", "Form"),
            ("Shapes.Shape.Circle", "Disc"),
            ("Shapes.Pt.x", "across"),
            ("Shapes.Ask.ask", "query"),
            ("Shapes.Ask", "Query"),
        ] {
            let mut session = Session::navigable_for_stack(STACK);
            session.use_test_std_cache();
            let files = BTreeMap::from([
                ("src/shapes.sw".to_string(), SHAPES.to_string()),
                ("src/drawing.sw".to_string(), DRAWING.to_string()),
            ]);
            let mut live = LiveProject::new(
                session,
                "shapes",
                Some("sources: [src]\n".to_string()),
                files,
            );
            finish(&mut live);
            let plan = live
                .rename_plan(&Target::Name(name.to_string()), new)
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            assert!(
                matches!(plan.promise, Promise::SameMeaningRenamed { .. }),
                "{name}"
            );
            let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
            assert_eq!(trial.problems, Problems::default(), "{name} to {new}");
            live.restore(trial).unwrap();
            // Without the name map, what the names are in changes.
            let Promise::SameMeaningRenamed { renames, .. } = plan.promise.clone() else {
                unreachable!()
            };
            let promise = Promise::SameMeaning { renames };
            let trial = checked(live.trial(&plan.edits, &promise).unwrap());
            assert!(!trial.problems.changed.is_empty(), "{name} to {new}");
            live.restore(trial).unwrap();
            // Hashed with the new names, the project as it is has the hashes
            // of the edited one.
            let reversed = plan.promise.reversed();
            let before = live.declaration_hashes_renamed(reversed.renaming().as_ref());
            let plain = live.declaration_hashes();
            let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
            live.keep(trial);
            let after = live.declaration_hashes();
            let diff = declhash::compare(&before, &after, &plan.promise);
            assert_eq!(diff, declhash::HashDiff::default(), "{name} to {new}");
            let diff = declhash::compare(&plain, &after, &plan.promise);
            assert!(!diff.changed.is_empty(), "{name} to {new}");
        }
    });
}

/// Names that `names::a_renamed_program_is_the_same_program` found refused
/// (SW-2631), though renaming each changes nothing.
#[test]
fn names_in_rarer_places_are_renamed() {
    const TREES: &str = "\
namespace Wood.Trees

import Std (List)

type Wrap (b: Type) (c: Type) = { item: b, v: c }

type Rose (a: Type) = | Leaf (x: a) | Node (w: Wrap (Rose a) a)

test \"shown\" := \"${(Leaf 1: Rose Nat)}\" == \"Leaf 1\"

type Box = | Box (inner: Nat)

def make (n: Nat): Box := Box.Box n

type Row = List Nat

def width (row: Row): Nat := row.length

rules ends := [List.appendNil]

theorem same ∀ (row: Row): row ++ [] = row := rewrite repeatedly [ends]
";
    const USES: &str = "\
namespace Wood.Uses

import Wood (Trees)
import Wood.Trees (Box, make)
import Pretty (pretty)

def Box.twice (b: Box): Nat := b.inner + b.inner

def four: Nat := (make 2).twice + (Trees.make 0).inner

interface Pretty (a: Type) = { pretty: a → Text }

def Pretty.both [auto p: Pretty a] (x y: a): Text := pretty x ++ pretty y
";
    let inner = || {
        let [line, column, ..] = at(TREES, "inner", 0);
        Target::At {
            path: "src/trees.sw".to_string(),
            line,
            column,
        }
    };
    let named = |name: &str| Target::Name(name.to_string());
    run(|| {
        for (target, new) in [
            // Printed by the `Show` made for a `Wrap` inside a `Rose`.
            (named("Wood.Trees.Wrap.item"), "part"),
            // A constructor's argument, whose name is in the type's hash.
            (inner(), "inside"),
            // With a constructor of its name, and a function of another
            // namespace.
            (named("Wood.Trees.Box"), "Crate"),
            (named("Wood.Trees.Row"), "Line"),
            (named("Wood.Trees.ends"), "tails"),
            // An item of an import, and the path of one.
            (named("Wood.Trees"), "Forest"),
            (named("Wood.Uses.Pretty"), "Shown"),
            (named("Wood.Uses"), "Users"),
        ] {
            let mut session = Session::navigable_for_stack(STACK);
            session.use_test_std_cache();
            let files = BTreeMap::from([
                ("src/trees.sw".to_string(), TREES.to_string()),
                ("src/uses.sw".to_string(), USES.to_string()),
            ]);
            let config = Some("sources: [src]\n".to_string());
            let mut live = LiveProject::new_loading_on_demand(session, "wood", config, files);
            live.skip_library_answers();
            finish(&mut live);
            let plan = live
                .rename_plan(&target, new)
                .unwrap_or_else(|e| panic!("{new}: {e:?}"));
            assert!(plan.caveats.is_empty(), "{new}: {:?}", plan.caveats);
            let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
            assert_eq!(trial.problems, Problems::default(), "{new}");
        }
    });
}

/// A rename of `target`, a full name or the place of the variable first
/// written so, is accepted and changes nothing that `source` means. Gives the
/// renamed text.
fn renames_alone(source: &str, target: &str, new: &str) -> String {
    let (mut live, plan) = planned_alone(source, target, new);
    let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
    assert_eq!(trial.problems, Problems::default(), "{new}");
    live.keep(trial);
    live.text("src/one.sw").expect("its text").to_string()
}

fn planned_alone(source: &str, target: &str, new: &str) -> (LiveProject, rename::RenamePlan) {
    let target = match target.contains('.') {
        true => Target::Name(target.to_string()),
        false => {
            let [line, column, ..] = at(source, target, 0);
            Target::At {
                path: "src/one.sw".to_string(),
                line,
                column: column + u32::from(target.starts_with('(')),
            }
        }
    };
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files = BTreeMap::from([("src/one.sw".to_string(), source.to_string())]);
    let config = Some("sources: [src]\n".to_string());
    let mut live = LiveProject::new_loading_on_demand(session, "one", config, files);
    live.skip_library_answers();
    finish(&mut live);
    let plan = live
        .rename_plan(&target, new)
        .unwrap_or_else(|e| panic!("{new}: {e:?}"));
    assert!(plan.caveats.is_empty(), "{new}: {:?}", plan.caveats);
    (live, plan)
}

/// A name written where nothing had to try it is renamed too: the `t` of a
/// `cases then t` that closes every case without it (SW-9347).
#[test]
fn a_name_that_was_never_tried_is_renamed() {
    const SOURCE: &str = "\
namespace Untried

type Shape = | Disc (side: Nat) | Flat

theorem Shape.fact ∀ (shape: Shape): shape = shape := byComputing

def chosen (shape: Shape): Nat := match shape with | Disc side => side | Flat => 0

theorem whole ∀ (shape: Shape) (b: Bool): (b ∧ True) = b := cases b then Shape.fact shape

theorem dotted ∀ (shape: Shape) (b: Bool): (b ∧ True) = b := cases b then shape.fact

theorem matched ∀ (shape: Shape) (b: Bool): (b ∧ True) = b :=
  cases b then match shape with
    | Disc _ => Shape.fact (Disc (chosen shape))
    | Flat => Shape.fact Flat
";
    run(|| {
        for (target, old, new) in [
            ("Untried.Shape.fact", "fact", "known"),
            ("Untried.Shape", "Shape", "Form"),
            ("Untried.Shape.Disc", "Disc", "Round"),
            ("Untried.Shape.Flat", "Flat", "Level"),
            ("Untried.chosen", "chosen", "picked"),
        ] {
            let text = renames_alone(SOURCE, target, new);
            assert_eq!(text, SOURCE.replace(old, new));
        }
    });
}

const ASKING: &str = "\
namespace Asking

ability Ask where
  ask: () → {Ask} Nat

ability Log where
  log: Nat → {Log} ()

def both(): {Ask, Log} Nat :=
  let n := ask ()
  log n
  n + 1

def quiet(): {Ask} Nat := handle both () with
  | return x => x
  | log _, k => k ()

def idle(): {Ask} Nat := 3

test \"both\" := (handle quiet () with | return x => x | ask _, k => k 4) == 5
";

/// A row lists its abilities by name, and that order is in the terms and their
/// hashes: a new name that sorts elsewhere still means the same (SW-9337).
#[test]
fn an_ability_whose_new_name_sorts_elsewhere_is_renamed() {
    run(|| {
        for (target, old, new) in [
            ("Asking.Ask", "Ask", "Zed"),
            ("Asking.Log", "Log", "Aim"),
            ("Asking.Ask", "Ask", "Bid"),
        ] {
            let text = renames_alone(ASKING, target, new);
            assert_eq!(
                text,
                ASKING
                    .replace(&format!("{old} "), &format!("{new} "))
                    .replace(&format!("{old}}}"), &format!("{new}}}"))
                    .replace(&format!("{old},"), &format!("{new},"))
            );
        }
    });
}

/// A rename that moves an ability in the rows and also changes what a row
/// has, or the order that two are handled in, is refused.
#[test]
fn a_changed_row_is_refused_beside_an_ability_that_moves() {
    run(|| {
        for new in ["Zed", "Bid"] {
            let (mut live, mut plan) = planned_alone(ASKING, "Asking.Ask", new);
            let idle = ASKING.find("def idle(): {").unwrap() + "def idle(): {".len();
            let line = ASKING[..idle].matches('\n').count() as u32;
            let edit = (plan.edits.iter_mut())
                .find(|edit| edit.range[0] == line)
                .expect("the row of `idle`");
            edit.new_text = "Log".to_string();
            let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
            let changed: Vec<&str> = (trial.problems.changed.iter())
                .map(|c| c.name.as_str())
                .collect();
            assert_eq!(changed, ["idle"], "{new}: {:?}", trial.problems);
            assert!(
                trial.problems.diagnostics.is_empty(),
                "{:?}",
                trial.problems
            );
            // Put back, the project is checked with its own order again.
            live.restore(trial).unwrap();
            let plan = live
                .rename_plan(&Target::Name("Asking.Ask".to_string()), new)
                .unwrap();
            let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
            assert_eq!(trial.problems, Problems::default(), "{new}");
        }
    });
}

/// `{ x }` is written out where a variable `x` is renamed, and comes back as
/// it was when it is renamed back (SW-9337).
#[test]
fn a_variable_renamed_and_back_leaves_its_puns() {
    const SOURCE: &str = "\
namespace Puns

type Point = { x: Nat, y: Nat }

def size: Nat := 3

def make (wide: Nat) (y: Nat): Point := { x = wide, y }

def moved (point: Point) (wide: Nat): Point := { point | x = wide }

def sum (point: Point): Nat := match point with
  | { x = across, y } => across + y

def same (point: Point) (wide: Nat): (Prop, Nat) := (point.x = wide, 1)
";
    run(|| {
        let text = renames_alone(SOURCE, "wide", "x");
        assert!(
            text.contains("def make (x: Nat) (y: Nat): Point := { x, y }"),
            "{text}"
        );
        assert_eq!(renames_alone(&text, "(x: Nat) (y", "wide"), SOURCE);
        // The other variables called `wide`, whose text is the same.
        let moved = SOURCE.replacen("wide", "broad", 2);
        let text = renames_alone(&moved, "wide", "x");
        assert!(text.contains("(x: Nat): Point := { point | x }"), "{text}");
        let same = moved.replacen("wide", "broad", 2);
        let text = renames_alone(&same, "wide", "x");
        assert!(text.contains("(point.x = x, 1)"), "{text}");
        let text = renames_alone(SOURCE, "across", "x");
        assert!(text.contains("| { x, y } => x + y"), "{text}");
        assert_eq!(renames_alone(&text, "x, y } =>", "across"), SOURCE);
    });
}

/// A rename says where `.size` is left as it is, as an error keeps what it names
/// from being known, and only there: not where it is another type's, nor in a
/// text, a comment or an attribute (SW-9363).
#[test]
fn a_rename_tells_the_places_it_cant_know() {
    const SOURCE: &str = "\
namespace Unsure

type Shape = | Disc (side: Nat) | Flat

def Shape.size (shape: Shape): Nat := match shape with | Disc side => side | Flat => 0

@[json]
type Box = { @[json.size \"n\"] size: Nat }

def known (shape: Shape) (box: Box): Nat := shape.size + box.size -- shape.size

def argument (shape: Shape): Nat := missing shape.size

def arm (shape: Shape): Nat := match shape with | Round side => shape.size | Flat => shape.size

def signature (shape: Missing): Text := \"shape.size ${shape.size}\"

def extra (shape: Shape): Nat := Nat.add 1 2 3 shape.size
";
    run(|| {
        let (_, plan) = planned_alone(SOURCE, "Unsure.Shape.size", "extent");
        let edits: Vec<u32> = plan.edits.iter().map(|edit| edit.range[0] + 1).collect();
        assert_eq!(edits, [5, 10]);
        assert_eq!(
            plan.notes,
            [
                "`.size` is left as it is at src/one.sw:12:51, src/one.sw:14:71, src/one.sw:14:92, \
                 src/one.sw:16:61, src/one.sw:18:54, in code with an error, where what it names isn't \
                 known: where it is `Unsure.Shape.size`, rename it by hand"
            ]
        );
        // The `.read` of a proof is no declaration's, and has no reference either.
        const PROOF: &str = "\
namespace Sure

type Shape = | Disc (side: Nat) | Flat

def Shape.read (shape: Shape): Nat := match shape with | Disc side => side | Flat => 0

theorem same ∀ (a: Nat) (b: Nat) (equal: (a == b) = True): a = b := equal.read
";
        let (_, plan) = planned_alone(PROOF, "Sure.Shape.read", "side");
        assert!(plan.notes.is_empty(), "{:?}", plan.notes);
        let (_, plan) = planned_alone(SOURCE, "Unsure.known", "seen");
        assert!(plan.notes.is_empty(), "{:?}", plan.notes);
    });
}

/// A test's name may begin as a type's members do: it is a text, and keeps
/// none of them from being renamed (SW-9363).
#[test]
fn a_type_named_in_a_tests_name_is_renamed() {
    const SOURCE: &str = "\
namespace Titled

type Shape = | Disc (side: Nat) | Flat

def Shape.size (shape: Shape): Nat := match shape with | Disc side => side | Flat => 0

test \"Shape.size of a flat one\" := Shape.size Flat == 0
";
    run(|| {
        let text = renames_alone(SOURCE, "Titled.Shape", "Form");
        let title = "\"Form.size of";
        assert_eq!(
            text,
            SOURCE
                .replace("Shape", "Form")
                .replace(title, "\"Shape.size of")
        );
    });
}

/// The types of a partial definition's requests and answers are named after
/// it, and a type's name is in its hash (SW-9335). So is which comes first of
/// two definitions that call each other and are otherwise the same, which
/// their names decide: `ping` and `pong`.
#[test]
fn a_definition_that_calls_itself_is_renamed() {
    const SOURCE: &str = "\
namespace Loose

def down (first: Nat): {Partial} Nat := down first

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def Tree.size (tree: Tree): {Partial} Nat := match tree with
  | Leaf => 1
  | Node left right => left.size + right.size

def even (n: Nat): {Partial} Bool := if n == 0 then True else odd (n - 1)

def odd (n: Nat): {Partial} Bool := if n == 0 then False else even (n - 1)

def user (n: Nat): {Partial} Nat := down n + Tree.size Leaf

theorem same: down = down := byComputing

def ping (n: Nat): Nat := match n with | Zero => 0 | Succ m => pong m

def pong (n: Nat): Nat := match n with | Zero => 0 | Succ m => ping m
";
    run(|| {
        for (target, new) in [
            ("Loose.down", "descend"),
            ("Loose.even", "zeven"),
            ("Loose.odd", "another"),
            ("Loose.Tree", "Wood"),
            ("Loose.Tree.size", "count"),
            ("Loose.ping", "zing"),
            // Its parameters are the names of a request's fields.
            ("first", "initial"),
        ] {
            renames_alone(SOURCE, target, new);
        }
    });
}

/// A library rename puts its new names back in the programs' hashes only if that
/// moves one of the library's (`stitchwort dev rename-library`). The name of one
/// of two definitions of one shape that call each other does, as it says which
/// comes first, and then what uses them has another hash too (SW-9347).
#[test]
fn a_name_that_orders_a_group_moves_hashes() {
    const SOURCE: &str = "\
namespace Group

def ping (n: Nat): Nat := match n with | Zero => 0 | Succ m => pong m

def pong (n: Nat): Nat := match n with | Zero => 0 | Succ m => ping m

def user (n: Nat): Nat := ping n
";
    run(|| {
        for (target, new, moves) in [
            ("Group.ping", "zing", true),
            ("Group.ping", "pang", false),
            ("Group.user", "zuser", false),
        ] {
            let (mut live, plan) = planned_alone(SOURCE, target, new);
            let plain = live.declaration_hashes();
            let reversed = plan.promise.reversed();
            let before = live.declaration_hashes_renamed(reversed.renaming().as_ref());
            assert_eq!(declhash::names_move(&plain, &before), moves, "{new}");
            let trial = checked(live.trial(&plan.edits, &plan.promise).unwrap());
            live.keep(trial);
            let after = live.declaration_hashes();
            let diff = declhash::compare(&before, &after, &plan.promise);
            assert_eq!(diff, declhash::HashDiff::default(), "{new}");
            let user = |all: &[DeclHash], name: &str| {
                let found = all.iter().find(|d| d.name == name);
                found.map(|d| d.hash).expect("declared")
            };
            if moves {
                assert_ne!(user(&plain, "Group.user"), user(&after, "Group.user"));
            }
        }
    });
}

/// A local definition is renamed, in another one too and in an arm that is
/// checked once for each case. A local method is renamed where a dot finds it
/// and where its whole name is written, and its type in both (SW-9336).
#[test]
fn a_local_definition_is_renamed() {
    const SOURCE: &str = "\
namespace Local

import Std (List)

type Shape = { side: Nat }

def count (shapes: List Shape) (most: Nat): Nat :=
  def Shape.fits (shape: Shape): Bool := shape.side <= most
  def Shape.both (shape: Shape): Bool := shape.fits && Shape.fits shape
  (shapes.filter (.both)).length + (shapes.filter Shape.fits).length

type Colour = | Red | Green | Blue

def mixed (colour: Colour) (n: Nat): {Partial} Nat := match colour with
  | Red => 0
  | _ =>
    def outer (rank: Nat): {Partial} Nat :=
      def inner (j: Nat): Nat := j + n
      if rank == 0 then inner rank else outer (rank - 1)
    outer 3
";
    run(|| {
        renames_alone(SOURCE, "fits", "suits");
        renames_alone(SOURCE, "both", "twice");
        renames_alone(SOURCE, "Local.Shape", "Form");
        renames_alone(SOURCE, "outer", "zone");
        renames_alone(SOURCE, "inner", "zest");
        renames_alone(SOURCE, "rank", "level");
    });
}

/// Every doc link that a check reads is renamed: in a comment above no
/// declaration, in a body, in one on a name under the renamed one (`price.eq1`,
/// `twice.go`), and where a constructor is written without its type. What the
/// file declares first may be a method (SW-9379).
#[test]
fn a_name_in_any_doc_link_is_renamed() {
    const SOURCE: &str = "\
--| The shop: [`price`], [`Red`], [`Colour`], [`Colour.Red`].
namespace Links

def Nat.doubled (n: Nat): Nat := n + n

--| A colour, [`Red`] or [`Blue`]; priced by [`price`].
type Colour =
  --| Like [`Blue`].
  | Red
  | Blue

--| What [`price`] and [`Links.price`] are for. [`Red`].

--| The price of a [`Colour`], by [`price.eq1`] for [`Links.Colour.Red`].
def price (colour: Colour): Nat := match colour with
  --| Dear: [`Red`], see [`price`].
  | Red => 2
  | Blue => 1

--| See [`twice.go`].
def twice (colour: Colour): Nat :=
  --| Uses [`price`] and [`twice.go`].
  def go (n: Nat): Nat := n + price colour
  go (price colour)

--| At the end, [`price`], [`twice`] and [`twice.go`].
";
    run(|| {
        for (target, new, word) in [
            ("Links.price", "cost", "price`"),
            ("Links.price", "cost", "price."),
            ("Links.Colour", "Hue", "Colour"),
            ("Links.Colour.Red", "Crimson", "Red"),
            ("Links.twice", "double", "twice"),
            ("go", "onward", "go`"),
        ] {
            let renamed = renames_alone(SOURCE, target, new);
            assert!(!renamed.contains(word), "{new}:\n{renamed}");
        }
    });
}

/// `stitchwort dev rename-library` plans over the library's answers and a
/// project's as one program's: the declaration is edited in the library's
/// file and the use in the project's.
#[test]
fn a_library_name_is_planned_with_the_library_as_program_files() {
    run(|| {
        let mut session = Session::navigable_for_stack(STACK);
        session.use_test_std_cache();
        let program = "namespace Other\n\nimport Std (Option)\n\ntheorem either (o: Option Nat): \
                       o = None ∨ ∃ (x: Nat) => o = Some x := Option.noneOrSome o\n";
        let mut live = LiveProject::new(
            session,
            "other",
            Some("sources: [src]\n".to_string()),
            BTreeMap::from([("src/other.sw".to_string(), program.to_string())]),
        );
        finish(&mut live);
        let mut library = Session::navigable_for_stack(STACK);
        library.use_test_std_cache();
        (library.elab)
            .check_library_targets(&["Option/Lemmas.sw".to_string(), "Bool/Bool.sw".to_string()])
            .unwrap();
        let mut answers = answers_from(&index_data(&library, "", &[]), &BTreeSet::new(), "");
        let programs = live.answers().into_iter();
        answers.extend(programs.filter(|(at, _)| matches!(at, Place::Program(_))));
        let mut answers = rename::as_program_files(answers, &|at| match at {
            Place::Library(path) => format!("std/{path}"),
            Place::Program(path) => format!("other/{path}"),
        });
        let text = |path: &str| match path.strip_prefix("std/") {
            Some(path) => {
                let mut library = stitchwort_elab::std_text().library.iter();
                library.find(|f| f.0 == path).map(|f| f.1.to_string())
            }
            None => Some(program.to_string()),
        };
        let lemmas = "std/Option/Lemmas.sw".to_string();
        let bool = "std/Bool/Bool.sw".to_string();
        let texts = BTreeMap::from([&lemmas, &bool].map(|f| (f.clone(), text(f).unwrap())));
        rename::outline_library(&mut answers, &texts, STACK);
        let target = Target::Name("Std.Option.noneOrSome".to_string());
        let plan = rename::plan_rename(&answers, &text, &target, "noneOrElseSome").unwrap();
        let edited = apply_edits(&plan.edits, &text).unwrap();
        assert!(edited["other/src/other.sw"].contains(":= Option.noneOrElseSome o"));
        assert!(edited[&lemmas].contains("theorem Option.noneOrElseSome "));

        // A doc link in a library file follows too (SW-9379).
        let target = Target::Name("Std.Bool.falseOfNotTrue".to_string());
        let plan = rename::plan_rename(&answers, &text, &target, "falseUnlessTrue").unwrap();
        let edited = apply_edits(&plan.edits, &text).unwrap();
        assert!(edited[&bool].contains("[`Bool.falseUnlessTrue`] the other way round"));
    });
}
