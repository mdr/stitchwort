//! Goals as data in `stitchwort check --index` (docs/proposals/code-navigation.md,
//! "Goals"; docs/research/agentic-proving.md T3), end to end with the built
//! command: each goal's hypotheses and target, its lemma, and a
//! counterexample as data; and long goals cut in the human output.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use serde_json::Value;
use stitchwort_driver::driver::{LibraryReader, fill_library_cache};

use crate::temp_folder::TempFolder;

/// `examples/goals/`.
fn goals_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/goals")
}

/// The examples of `examples/goals/`: name (less `.sw`) and text.
fn examples() -> Vec<(String, String)> {
    let mut all: Vec<(String, String)> = std::fs::read_dir(goals_dir())
        .unwrap()
        .filter_map(|entry| {
            let path = entry.unwrap().path();
            let name = path.file_name()?.to_str()?.strip_suffix(".sw")?.to_string();
            Some((name, std::fs::read_to_string(&path).unwrap()))
        })
        .collect();
    all.sort();
    all
}

/// Whether `name` matches the `EXAMPLES` filter `filter`, as the example
/// sweeps of the `running` binary read it: empty means every example,
/// otherwise those whose file name contains one of its comma-separated
/// parts.
fn matches(filter: &str, name: &str) -> bool {
    let file = format!("{name}.sw");
    filter.trim().is_empty()
        || filter
            .split(',')
            .map(str::trim)
            .any(|part| !part.is_empty() && file.contains(part))
}

/// The `EXAMPLES` filter: empty when unset.
fn filter() -> String {
    std::env::var("EXAMPLES").unwrap_or_default()
}

/// How many tests each sweep over the examples is split into. One test for
/// all of them ran past nextest's limit on a loaded machine (SW-8027).
const PARTS: usize = 8;

/// The examples of part `part` (from 0) of `all`: every [`PARTS`]th, in the
/// order of their names, so the parts stay the same size as examples are
/// added.
fn part_of<T: Clone>(all: &[T], part: usize) -> Vec<T> {
    assert!(part < PARTS);
    (all.iter().skip(part).step_by(PARTS).cloned()).collect()
}

/// Part `part`'s examples that `EXAMPLES` keeps.
fn share(part: usize) -> Vec<(String, String)> {
    let filter = filter();
    let mut share = part_of(&examples(), part);
    share.retain(|(name, _)| matches(&filter, name));
    share
}

/// The library comes from the cache that the language server's tests and
/// `goal_at`'s share, and the file or project
/// under test is checked afresh each time (`--no-project-cache`). With
/// `--no-cache` every run loaded the library from its source, 4 to 9 s of a
/// run that otherwise takes about one (SW-8027).
fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lsp-check-cache");
    // Full already when nextest runs this (`dev/warm-server-tests`).
    fill_library_cache(&cache, 64 << 20, LibraryReader::Editor).unwrap();
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .arg("--no-project-cache")
        .arg("--cache-dir")
        .arg(cache)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
}

/// A scratch folder of its own for `test`.
fn scratch(test: &str) -> TempFolder {
    TempFolder::new(&format!("stitchwort-goal-index-{test}"))
}

/// The index `check --index -` writes for the file `name` in `dir`.
fn index_of(dir: &Path, name: &str) -> Value {
    let output = stitchwort(dir, &["check", "--strict", "--index", "-", name]);
    let json = std::str::from_utf8(&output.stdout).unwrap();
    serde_json::from_str(json).unwrap_or_else(|e| panic!("{name}: {e}\n{json}"))
}

/// The index's diagnostics.
fn diagnostics(index: &Value) -> Vec<Value> {
    index["diagnostics"].as_array().unwrap().clone()
}

fn is_goal(d: &Value) -> bool {
    d["severity"] == "goal"
}

/// How many examples are checked at once. Each check is a process of about
/// 80 MB; one per example, the tests together came to 3.5 GB and went over
/// the quick tier's memory cap (docs/testing.md, "Memory").
const AT_ONCE: usize = 4;

/// Runs `f` on each example of part `part` that `EXAMPLES` keeps,
/// [`AT_ONCE`] at a time, in the examples' order.
fn each_example<T: Send>(part: usize, f: impl Fn(&str, &str) -> T + Sync) -> Vec<(String, T)> {
    let all = share(part);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut results: Vec<(usize, String, T)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..AT_ONCE)
            .map(|_| {
                let (f, all, next) = (&f, &all, &next);
                s.spawn(move || {
                    let mut done = Vec::new();
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some((name, text)) = all.get(i) else {
                            return done;
                        };
                        done.push((i, name.clone(), f(name, text)));
                    }
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });
    results.sort_by_key(|(i, ..)| *i);
    results.into_iter().map(|(_, name, t)| (name, t)).collect()
}

/// The two sweeps over the examples, one test of each per part: `$index`
/// is [`goal_examples_in_the_index`] and `$lemmas` is
/// [`lemmas_check_as_the_same_goal`] on part `$part`.
macro_rules! sweeps_in_parts {
    ($($part:literal: $index:ident, $lemmas:ident;)*) => {
        $(
            #[test]
            fn $index() {
                goal_examples_in_the_index($part);
            }

            #[test]
            fn $lemmas() {
                lemmas_check_as_the_same_goal($part);
            }
        )*

        /// The parts the sweeps' tests are written for.
        const WRITTEN_PARTS: &[usize] = &[$($part),*];
    };
}

sweeps_in_parts! {
    0: goal_examples_in_the_index_part_1_of_8, lemmas_check_as_the_same_goal_part_1_of_8;
    1: goal_examples_in_the_index_part_2_of_8, lemmas_check_as_the_same_goal_part_2_of_8;
    2: goal_examples_in_the_index_part_3_of_8, lemmas_check_as_the_same_goal_part_3_of_8;
    3: goal_examples_in_the_index_part_4_of_8, lemmas_check_as_the_same_goal_part_4_of_8;
    4: goal_examples_in_the_index_part_5_of_8, lemmas_check_as_the_same_goal_part_5_of_8;
    5: goal_examples_in_the_index_part_6_of_8, lemmas_check_as_the_same_goal_part_6_of_8;
    6: goal_examples_in_the_index_part_7_of_8, lemmas_check_as_the_same_goal_part_7_of_8;
    7: goal_examples_in_the_index_part_8_of_8, lemmas_check_as_the_same_goal_part_8_of_8;
}

/// The sweeps' tests have one part each, and the parts together are every
/// example of `examples/goals/`, each in exactly one. An `EXAMPLES` part
/// that matches no example fails here, where otherwise every sweep would
/// run nothing and pass.
#[test]
fn the_parts_cover_every_example_exactly_once() {
    assert_eq!(WRITTEN_PARTS, (0..PARTS).collect::<Vec<_>>());
    let all: Vec<String> = examples().into_iter().map(|(name, _)| name).collect();
    assert!(!all.is_empty());
    let mut covered: Vec<String> = (0..PARTS).flat_map(|part| part_of(&all, part)).collect();
    assert_eq!(covered.len(), all.len(), "an example in two parts");
    covered.sort();
    assert_eq!(covered, all);

    let filter = filter();
    let unmatched: Vec<&str> = filter
        .split(',')
        .map(str::trim)
        .filter(|part| !part.is_empty() && !all.iter().any(|name| matches(part, name)))
        .collect();
    assert!(
        unmatched.is_empty(),
        "EXAMPLES={filter}: no file name in examples/goals contains {unmatched:?}"
    );
    if !filter.trim().is_empty() {
        let kept: usize = (0..PARTS).map(|part| share(part).len()).sum();
        assert_eq!(
            kept,
            all.iter().filter(|name| matches(&filter, name)).count()
        );
    }
}

#[test]
fn the_examples_filter_takes_parts_of_file_names() {
    assert!(matches("", "match-branches"));
    assert!(matches("branches", "match-branches"));
    assert!(matches("branches.sw", "match-branches"));
    assert!(matches("other, match-", "match-branches"));
    assert!(!matches("other,none", "match-branches"));
    let ten: Vec<usize> = (0..10).collect();
    assert_eq!(part_of(&ten, 1), [1, 1 + PARTS]);
}

/// Each goal example's diagnostics in the index, snapshotted: the `goal`
/// member (hypotheses, target, lemma) and, where the search found one, the
/// `counterexample` member. Every goal has a `goal`, its parts agreeing with
/// its label.
fn goal_examples_in_the_index(part: usize) {
    let results = each_example(part, |name, _| {
        let index = index_of(&goals_dir(), &format!("{name}.sw"));
        assert_eq!(index["version"], 4);
        let diagnostics = diagnostics(&index);
        for d in diagnostics.iter().filter(|d| is_goal(d)) {
            let goal = &d["goal"];
            let mut lines: Vec<String> = goal["hypotheses"]
                .as_array()
                .unwrap()
                .iter()
                .flat_map(|h| {
                    let line = match h["value"].as_str() {
                        Some(v) => format!(
                            "{}: {} := {v}",
                            h["name"].as_str().unwrap(),
                            h["type"].as_str().unwrap()
                        ),
                        None => format!(
                            "{}: {}",
                            h["name"].as_str().unwrap(),
                            h["type"].as_str().unwrap()
                        ),
                    };
                    let computed = (h["typeComputed"].as_str())
                        .and_then(stitchwort_syntax::computes_to_shown)
                        .map(|c| format!("  computes to {c}"));
                    std::iter::once(line).chain(computed)
                })
                .collect();
            lines.extend(
                goal["facts"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|f| f.as_str().unwrap().to_string()),
            );
            lines.push(format!("⊢ {}", goal["target"].as_str().unwrap()));
            if let Some(computed) =
                (goal["targetComputed"].as_str()).and_then(stitchwort_syntax::computes_to_shown)
            {
                // The label leaves out a long one; the index has it all.
                lines.push(format!("  computes to {computed}"));
            }
            assert_eq!(
                d["labels"][0]["message"].as_str().unwrap(),
                lines.join("\n"),
                "{name}: the goal's parts disagree with its label"
            );
        }
        serde_json::to_string_pretty(&diagnostics).unwrap()
    });
    for (name, json) in results {
        insta::assert_snapshot!(format!("goal_index__{name}"), json);
    }
}

/// Each lemma the index gives, pasted at the end of its example's file and
/// checked again, is a goal with the same hypotheses and target. A summary
/// of which goals have a lemma is snapshotted, one snapshot per example
/// (`goal_index__lemmas__NAME`), so that `EXAMPLES` can check or record one
/// example's alone. An example's lemmas are pasted together, in one file,
/// so each example is checked once.
fn lemmas_check_as_the_same_goal(part: usize) {
    let dir = scratch(&format!("lemmas-{part}"));
    let results = each_example(part, |name, text| {
        let index = index_of(&goals_dir(), &format!("{name}.sw"));
        let mut summary = Vec::new();
        let all = diagnostics(&index);
        let mut pasted = Vec::new();
        for (i, d) in all.iter().filter(|d| is_goal(d)).enumerate() {
            let goal = &d["goal"];
            let Some(lemma) = goal["lemma"].as_str() else {
                summary.push(format!("{name} goal {}: no lemma", i + 1));
                continue;
            };
            summary.push(format!("{name} goal {}: {lemma}", i + 1));
            pasted.push((d, lemma));
        }
        if pasted.is_empty() {
            return summary;
        }
        let file = format!("{name}-lemmas.sw");
        let lemmas: Vec<&str> = pasted.iter().map(|(_, l)| *l).collect();
        std::fs::write(
            dir.join(&file),
            format!("{text}\n{}\n", lemmas.join("\n\n")),
        )
        .unwrap();
        let again = diagnostics(&index_of(&dir, &file));
        for (d, lemma) in pasted {
            let goal = &d["goal"];
            let lemma_name = lemma.split([' ', ':']).nth(1).unwrap();
            let found: Vec<&Value> = again
                .iter()
                .filter(|d| d["message"] == format!("in `{lemma_name}`"))
                .collect();
            assert_eq!(
                found.len(),
                1,
                "{name}: `{lemma}` gives no goal (or several):\n{again:#?}"
            );
            let found = found[0];
            assert!(is_goal(found), "{name}: `{lemma}`:\n{found:#}");
            // The lemma states what the goal computes to, which it prints as
            // written.
            let computed = |goal: &'_ Value| {
                match &goal["targetComputed"] {
                    Value::Null => &goal["target"],
                    computed => computed,
                }
                .clone()
            };
            // The goal's facts (`m ≠ 5`) are the lemma's hypotheses.
            let mut hypotheses = goal["hypotheses"].as_array().unwrap().clone();
            let facts: Vec<&Value> = goal["facts"].as_array().into_iter().flatten().collect();
            // Named `h`, `h2`, …, skipping a name the goal already has.
            let taken: Vec<String> = (hypotheses.iter())
                .map(|h| h["name"].as_str().unwrap().to_string())
                .collect();
            let mut n = 0;
            for fact in &facts {
                let name = loop {
                    n += 1;
                    let name = if n == 1 {
                        "h".to_string()
                    } else {
                        format!("h{n}")
                    };
                    if !taken.contains(&name) {
                        break name;
                    }
                };
                // An unnamed fact is listed as `_: P`; the lemma takes `P`.
                let fact = fact.as_str().unwrap();
                let fact = fact.strip_prefix("_: ").unwrap_or(fact);
                hypotheses.push(serde_json::json!({"name": name, "type": fact}));
            }
            assert_eq!(
                (&found["goal"]["hypotheses"], computed(&found["goal"])),
                (&Value::Array(hypotheses), computed(goal)),
                "{name}: `{lemma}` is another goal"
            );
            assert!(found["goal"]["facts"].is_null());
            if goal["targetComputed"].is_null() && facts.is_empty() {
                assert_eq!(found["labels"][0]["message"], d["labels"][0]["message"]);
            }
            // Its own lemma is itself, renamed.
            assert_eq!(
                found["goal"]["lemma"].as_str().map(|l| l.replacen(
                    &format!("{lemma_name}Goal1"),
                    lemma_name,
                    1
                )),
                Some(lemma.to_string())
            );
        }
        summary
    });
    for (name, summary) in results {
        let made = summary.iter().filter(|s| !s.ends_with("no lemma")).count();
        insta::assert_snapshot!(
            format!("goal_index__lemmas__{name}"),
            format!(
                "{made} lemmas, {} goals without one\n\n{}",
                summary.len() - made,
                summary.join("\n")
            )
        );
    }
}

/// Deciding which lemma to offer elaborates the goal's written text as a
/// file of its own; nothing it notes may land in the real file. Its text
/// (`0 < 1`, `pick True < 2`) parsed at offsets of the real file once put
/// references on the comment lines at the top of these examples.
#[test]
fn the_lemma_check_leaves_no_references_in_the_file() {
    for name in [
        "closed-comparison-as-written",
        "arm-as-written-computes",
        "match-branches",
    ] {
        let text = std::fs::read_to_string(goals_dir().join(format!("{name}.sw"))).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        let index = index_of(&goals_dir(), &format!("{name}.sw"));
        for r in index["refs"].as_array().unwrap() {
            if r["file"] != 0 {
                continue;
            }
            let line = r["range"][0].as_u64().unwrap() as usize;
            assert!(
                !lines[line].trim_start().starts_with("--"),
                "{name}: a reference at {} in a comment: {r}",
                r["range"]
            );
        }
    }
}

/// A line of a goal longer than 400 characters is cut in the middle on the
/// command line, unless `--full-goals`; the index has it all.
#[test]
fn long_goal_lines_are_cut_in_the_middle() {
    let dir = scratch("long");
    let sum = "x + ".repeat(150);
    std::fs::write(
        dir.join("long.sw"),
        format!("theorem long (x: Nat): {sum}x = 1 := ?\n"),
    )
    .unwrap();
    // The index has the whole goal.
    let index = index_of(&dir, "long.sw");
    let goal = &index["diagnostics"][0];
    let target = goal["goal"]["target"].as_str().unwrap();
    assert_eq!(target, format!("{sum}x = 1"));
    let label = goal["labels"][0]["message"].as_str().unwrap();
    assert_eq!(label, format!("x: Nat\n⊢ {target}"));

    // The command line cuts its line in the middle, keeping 200 characters
    // each side; the short line isn't cut.
    let cut = String::from_utf8(stitchwort(&dir, &["check", "long.sw"]).stderr).unwrap();
    let left_out = target.chars().count() + "⊢ ".chars().count() - 400;
    assert!(
        cut.contains(&format!(
            "…[{left_out} characters left out; --full-goals shows them]…"
        )),
        "{cut}"
    );
    assert!(!cut.contains(&format!("⊢ {target}")), "{cut}");
    assert!(cut.contains("⊢ x + x + x"), "{cut}");
    assert!(cut.contains("+ x + x = 1\n"), "{cut}");
    assert!(cut.contains("╰── x: Nat\n"), "{cut}");

    let full =
        String::from_utf8(stitchwort(&dir, &["check", "--full-goals", "long.sw"]).stderr).unwrap();
    assert!(full.contains(&format!("⊢ {target}\n")), "{full}");
    assert!(!full.contains("left out"), "{full}");
}

/// `--full-goals` also shows the terms in error messages whole: the sides of
/// an `E-REFL` and the goal in an `E-REWRITE-NOTHING`'s notes are otherwise
/// cut with `…` once they pass about 240 characters (SW-7012).
#[test]
fn full_goals_shows_error_terms_whole() {
    let dir = scratch("full-terms");
    let sum = (1..=60)
        .map(|i| (i * 1_000_003).to_string())
        .collect::<Vec<_>>()
        .join(" + ");
    let branches = format!(
        "if x == 1 then {sum} else if x == 2 then {sum} else if x == 3 then {sum} else {sum}"
    );
    std::fs::write(
        dir.join("long.sw"),
        format!(
            "theorem refl1: {sum} = 5 := byComputing\n\
             theorem rw1 (x z w: Nat) (h: z = w) (p: Nat -> Prop) (k: p w): p ({branches}) :=\n  \
             rewrite h then k\n"
        ),
    )
    .unwrap();
    let text = |args: &[&str]| String::from_utf8(stitchwort(&dir, args).stderr).unwrap();
    let cut = text(&["check", "long.sw"]);
    assert!(cut.contains('…'), "{cut}");
    assert!(!cut.contains(&format!("`{sum} = 5` is false")), "{cut}");
    assert!(!cut.contains(&format!("`p ({branches})`")), "{cut}");

    let full = text(&["check", "--full-goals", "long.sw"]);
    // The one `…` left is the note's own `rewrite <- …`.
    assert_eq!(full.matches('…').count(), 1, "{full}");
    assert!(full.contains(&format!("`{sum} = 5` is false")), "{full}");
    assert!(
        full.contains(&format!("goal as written: `p ({branches})`")),
        "{full}"
    );
}

/// With `--full-goals`, what a side computes to is whole too, however far
/// down a list goes (SW-3841); a value too large to read back still shows its
/// top.
#[test]
fn full_goals_shows_a_computed_side_whole() {
    let dir = scratch("full-computed");
    std::fs::write(
        dir.join("side.sw"),
        "import Std (List, Nat)\n\n\
         theorem side ∀ (n: Nat): (List.range 0 40).map (i => i + n) = [] := byComputing\n\n\
         theorem huge ∀ (n: Nat): (List.range 0 300000).map (i => i + n) = [] := byComputing\n",
    )
    .unwrap();
    let notes = |args: &[&str]| -> Vec<String> {
        let said = String::from_utf8(stitchwort(&dir, args).stderr).unwrap();
        let notes = (said.lines()).filter(|line| line.contains("computing the left side gives"));
        notes.map(str::to_string).collect()
    };
    let cut = notes(&["check", "side.sw"]);
    assert_eq!(cut.len(), 2, "{cut:?}");
    assert!(cut.iter().all(|note| note.contains('…')), "{cut:?}");
    let full = notes(&["check", "--full-goals", "side.sw"]);
    assert_eq!(full.len(), 2, "{full:?}");
    assert!(!full[0].contains('…'), "{full:?}");
    assert!(full[0].contains("39"), "{full:?}");
    assert!(full[1].contains('…'), "{full:?}");
}

/// `--color=always` colours the messages on a pipe, and `never` and the
/// default (a pipe isn't a terminal) leave the same text without codes.
#[test]
fn color_flag_adds_escapes_only() {
    let dir = scratch("color");
    std::fs::write(dir.join("c.sw"), "def x: Nat := nope\n").unwrap();
    let text = |args: &[&str]| String::from_utf8(stitchwort(&dir, args).stderr).unwrap();
    let always = text(&["check", "--color=always", "c.sw"]);
    assert!(always.contains("\u{1b}[38;"), "{always:?}");
    let never = text(&["check", "--color=never", "c.sw"]);
    assert!(!never.contains('\u{1b}'), "{never:?}");
    assert_eq!(text(&["check", "c.sw"]), never);
    let stripped: String = {
        let mut out = String::new();
        let mut chars = always.chars();
        while let Some(c) = chars.next() {
            if c == '\u{1b}' {
                chars.by_ref().find(|&c| c == 'm');
            } else {
                out.push(c);
            }
        }
        out
    };
    assert_eq!(stripped, never);
}

/// A goal printed in a file, pasted back into that file as the statement of
/// a lemma, checks with no error and is the same goal (SW-918): each name
/// is printed as that file can write it. `List.count` needs `import Std
/// (List)`; without it the goal says `Std.List.count`; in a namespace with
/// a `count` of its own, `List.count`, not `count`.
#[test]
fn printed_goals_paste_back_as_lemmas() {
    let dir = scratch("paste");
    let statement = "(xs: List Nat): xs.count (n => n % 2 == 0) ≤ xs.length";
    let cases = [
        ("no-import", format!("theorem evensLe {statement} := ?\n")),
        (
            "import",
            format!("import Std (List)\n\ntheorem evensLe {statement} := ?\n"),
        ),
        (
            "namespace",
            format!(
                "namespace Paste.Here\n\nimport Std (List, Nat)\n\n\
                 def count (n: Nat): Nat := n\n\n\
                 theorem evensLe {statement} := ?\n\n\
                 theorem counted (xs: List Nat): count xs.length = xs.length := ?\n"
            ),
        ),
        (
            "hypotheses",
            "theorem mapKeepsLength (xs: List Nat) (h: xs.all (n => n < 10) = True): \
             (xs.map (n => n + 1)).length = xs.length := ?\n"
                .to_string(),
        ),
        // `==` is printed as `==` where it decides by what `==` would
        // choose: a definition of the two sides (`Nat.decEq`, a record's
        // derived one), or a list's, which takes its items' (SW-934).
        (
            "equations",
            "type Item = { id: Nat }\n\n\
             theorem decided (xs: List Nat) (b: Bool) (i: Int) (c: Char) (s: Text) (it: Item): \
             (b == True) = (i == 0) ∧ (c == 'a') = (s == \"x\") ∧ (it == it) = True \
             ∧ (xs == []) = True := ?\n"
                .to_string(),
        ),
        // SW-937: an `Int` that isn't a literal is printed as written,
        // `OfNat n` as `n.toInt`, `NegSucc m` as `-(m + 1).toInt` and
        // `Int.neg x` as `-x`.
        (
            "integers",
            "theorem ints (n: Nat) (m: Nat) (x: Int): \
             OfNat n + x = -x * NegSucc m + (5).toInt + (n * 2).toInt := ?\n"
                .to_string(),
        ),
        // SW-934: a decision computed a step (`Nat.decEq (Succ m) (Succ
        // m)` is `Nat.decEqFrom (Succ m) (Succ m) (Nat.equal m m) rfl`, and
        // a list's is `List.decConsThen …`) is printed as the `==` it came from.
        (
            "computed",
            "import Std (List)\n\ntheorem keep (m: Nat) (rest: List Nat): \
             List.filter (Cons (Succ m) rest) (n => n == Succ m) = Cons (Succ m) (List.filter rest (n => n == Succ m)) :=\n  \
             List.filterKeep _ _ _ ?\n\n\
             theorem keepList (m: Nat) (xs: List Nat) (rest: List (List Nat)): \
             List.filter (Cons (Cons m xs) rest) (n => n == Cons m xs) = Cons (Cons m xs) (List.filter rest (n => n == Cons m xs)) :=\n  \
             List.filterKeep _ _ _ ?\n"
                .to_string(),
        ),
    ];
    let mut shown = Vec::new();
    for (name, text) in cases {
        let file = format!("{name}.sw");
        std::fs::write(dir.join(&file), &text).unwrap();
        let index = index_of(&dir, &file);
        let goals: Vec<Value> = diagnostics(&index).into_iter().filter(is_goal).collect();
        assert!(!goals.is_empty(), "{name}: no goal:\n{index:#}");
        for (i, d) in goals.iter().enumerate() {
            let goal = &d["goal"];
            let mut lemma = format!("theorem pasted{i}");
            for h in goal["hypotheses"].as_array().unwrap() {
                assert!(h["value"].is_null(), "{name}: a `let` in the goal");
                let (x, ty) = (h["name"].as_str().unwrap(), h["type"].as_str().unwrap());
                lemma.push_str(&format!(" ({x}: {ty})"));
            }
            lemma.push_str(&format!(": {} := ?", goal["target"].as_str().unwrap()));
            shown.push(format!("{name}: {lemma}"));
            let pasted = format!("{name}-{i}.sw");
            std::fs::write(dir.join(&pasted), format!("{text}\n{lemma}\n")).unwrap();
            let again = diagnostics(&index_of(&dir, &pasted));
            let errors: Vec<&Value> = again.iter().filter(|d| d["severity"] == "error").collect();
            assert!(
                errors.is_empty(),
                "{name}: `{lemma}` doesn't check: {errors:#?}"
            );
            let found: Vec<&Value> = again
                .iter()
                .filter(|d| d["message"] == format!("in `pasted{i}`"))
                .collect();
            assert_eq!(found.len(), 1, "{name}: `{lemma}`: {again:#?}");
            let again = &found[0]["goal"];
            assert_eq!(
                (&again["hypotheses"], &again["target"]),
                (&goal["hypotheses"], &goal["target"]),
                "{name}: `{lemma}` is another goal"
            );
        }
    }
    insta::assert_snapshot!("goal_index__pasted", shown.join("\n"));
}

/// In a project, a name reached through a namespace imported as a
/// qualifier (`import Shop (Spec)`) is printed `Spec.total`, the shortest
/// name that means it in the file (docs/proposals/import-aliases.md §6.3);
/// one imported under another name (`total as charged`) by that name. The
/// goal pasted back as a lemma checks as the same goal.
#[test]
fn goals_print_imported_names_as_the_file_writes_them() {
    let dir = scratch("namespace-item");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/shop.sw"),
        "namespace Shop\n\ndef total (prices: List Nat): Nat := prices.sum\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/spec.sw"),
        "namespace Shop.Spec\n\n\
         def total: List Nat -> Nat\n  | [] => 0\n  | Cons p rest => p + total rest\n",
    )
    .unwrap();
    // The import's items, and the goal printed.
    let cases = [
        ("Spec", "Spec.total xs = Shop.total xs"),
        ("Spec, total", "Spec.total xs = total xs"),
        // Under other names (`import M (x as y)`): the names this file uses.
        ("Spec as S, total as charged", "S.total xs = charged xs"),
        ("Spec, Spec as S", "Spec.total xs = Shop.total xs"),
    ];
    for (items, expected) in cases {
        let text = format!(
            "namespace Shop.Proofs\n\nimport Shop ({items})\n\n\
             theorem agree (xs: List Nat): Shop.Spec.total xs = Shop.total xs := ?\n"
        );
        std::fs::write(dir.join("src/proofs.sw"), &text).unwrap();
        let index = index_of(&dir, "Shop.Proofs");
        let goals: Vec<Value> = diagnostics(&index).into_iter().filter(is_goal).collect();
        assert_eq!(goals.len(), 1, "{items}: {index:#}");
        let goal = &goals[0]["goal"];
        let printed = goal["target"].as_str().unwrap();
        assert_eq!(printed, expected, "{items}");
        // Pasted back, it checks, and is the same goal.
        std::fs::write(
            dir.join("src/proofs.sw"),
            format!("{text}\ntheorem pasted (xs: List Nat): {printed} := ?\n"),
        )
        .unwrap();
        let again = diagnostics(&index_of(&dir, "Shop.Proofs"));
        let errors: Vec<&Value> = again.iter().filter(|d| d["severity"] == "error").collect();
        assert!(errors.is_empty(), "{items}: {errors:#?}");
        let found: Vec<&Value> = again
            .iter()
            .filter(|d| d["message"] == "in `pasted`")
            .collect();
        assert_eq!(found.len(), 1, "{items}: {again:#?}");
        assert_eq!(found[0]["goal"]["target"], goal["target"], "{items}");
    }
}

/// SW-1027: the cases `E-NONEXHAUSTIVE` lists are data in the index: the
/// `missing` member has `patterns` (as the report lists them, at most 20)
/// and `more` (how many are left out), in the order of the constructors.
#[test]
fn missing_cases_are_data_in_the_index() {
    let reject = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/reject");
    let dir = scratch("missing");
    let missing_of = |name: &str| {
        let file = format!("{name}.sw");
        std::fs::copy(reject.join(&file), dir.join(&file)).unwrap();
        let index = index_of(&dir, &file);
        let found: Vec<Value> = diagnostics(&index)
            .into_iter()
            .filter(|d| d["code"] == "E-NONEXHAUSTIVE")
            .collect();
        assert_eq!(found.len(), 1, "{name}: {found:?}");
        found[0].clone()
    };
    let strings = |v: &Value| -> Vec<String> {
        v.as_array()
            .unwrap()
            .iter()
            .map(|p| p.as_str().unwrap().to_string())
            .collect()
    };

    let d = missing_of("missing-cases-several");
    assert_eq!(strings(&d["missing"]["patterns"]), ["Square _", "Tri _ _"]);
    assert_eq!(d["missing"]["more"], 0);
    let message = d["message"].as_str().unwrap();
    assert!(
        message.ends_with("no arm matches `Square _` or `Tri _ _`"),
        "{message}"
    );

    let d = missing_of("missing-cases-nested");
    assert_eq!(
        strings(&d["missing"]["patterns"]),
        ["(None, False)", "(Some _, True)"]
    );

    // An impossible constructor (`BoolE` in an `Expr TInt`) isn't listed.
    let d = missing_of("missing-cases-indexed");
    assert_eq!(strings(&d["missing"]["patterns"]), ["Add _ _", "If _ _ _"]);

    let d = missing_of("missing-cases-cap");
    let patterns = strings(&d["missing"]["patterns"]);
    assert_eq!(patterns.len(), 20);
    assert_eq!((patterns[0].as_str(), patterns[19].as_str()), ("LB", "LU"));
    assert_eq!(d["missing"]["more"], 3);
    let notes = strings(&d["notes"]);
    assert!(notes[0].ends_with("\nand 3 more"), "{notes:?}");
}
