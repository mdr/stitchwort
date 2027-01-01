//! Rewrites that can't change what a program means (SW-686): each accepted
//! example is written another way and checked again. It must still be
//! accepted, with the same terms, warnings and test results.
//!
//! **The rewrites** ([`Kind`]) are made on the text, at places that the
//! parser's tree and the editor's index of names ([`sites`]) show to be safe:
//!
//! | Name | What it does | Not where |
//! |---|---|---|
//! | `local` | gives a variable, a parameter or a pattern's variable a name used nowhere | a call names an argument so; the function performs `Partial`; it is a local function; or a `byWalking` says a name that it may get from it |
//! | `shadow` | gives it the name of a definition of the file | the same; the declaration mentions that; or the variable is a type, or is one the header generalises over, which it doesn't over a definition's name |
//! | `brackets` | puts brackets round an argument, an operand or a body | |
//! | `curry` | writes `f x y` as `(f x) y` | an argument is given by name or by a pipe; `f` is a constructor or one of `Quot`'s; or a `match induct` is on it |
//! | `pipe` | writes `f x y` as `x \|> f y` | an argument is given by name or by a pipe; `f` is a constructor; a `match induct` is on it; or the file has a reading |
//! | `dot-pipe` | writes `x.f y` as `x \|> .f y` | the same as `pipe`; or `x` is a section |
//! | `swap` | swaps two declarations next to each other | |
//! | `unused` | adds a definition nothing uses | |
//! | `import` | writes one `import` line as two | |
//! | `let` | binds an argument first, in the body of a definition | something performs or recurses by a measure; a theorem mentions the definition; or the argument takes its type from its place |
//! | `type` | writes the type of a `let`, as the compiler prints it | it prints something that can't be written, as a row given to a type or a function the compiler made; or it is a function's and a call names its arguments |
//! | `arms` | swaps two arms with different constructors in front | one has a condition, or the file calls an equation by its number or does induction on a function |
//!
//! **What stays equal.** For every rewrite: the program is accepted, each of
//! its tests ends as it did, and the warnings (`W-…`) are the same, but that
//! `shadow` may warn of the name it hides, and `local` may end that warning of
//! the variable it renames. Each declaration keeps its content
//! hash, but for `let`, whose terms hold the `let`, and `type`: the term of a
//! value read with no type known may keep the type found for it. Nor are any
//! compared in a case where `curry`, `pipe` or `dot-pipe` rewrites a
//! declaration that performs something, whose terms follow how a call is
//! written; where `curry` splits a call of a function with a default, which is
//! then a lambda over the rest; or where `pipe` pipes in what may be a
//! constructor's value, a list, a lambda or a section, whose term may keep its
//! type too. `arms` doesn't
//! compare what is derived from a function in the order of its arms: its
//! helpers (`f.%proof1`), `f.eq1` and on, and `f.induct`. The hints (`L-…`) are
//! about how a program is written, names too, so they are compared only for
//! `swap`, `unused`, `import` and `arms`. Where a warning is isn't compared,
//! nor their order; a new name in one is read as the old.
//!
//! A rewrite that turns out to change the meaning by the language's own rules
//! (`docs/syntax.md`) is a mistake here: narrow where it applies, by what the
//! program has there, never by a file's name.
//!
//! [`names`] renames every kind of name, with `stitchwort rename`'s own code.
//! `named_arguments` (positional and named), `dot_prefix` (dot and prefix) and
//! `fmt_hashes` (layout) are sweeps of their own, whose rewrites aren't
//! repeated here.
//!
//! **A run.** Each case is one example and one rewrite, at every place it
//! applies that doesn't meet another, or at one to three. A failure is made
//! smaller, to one place if that is enough, and its program written to
//! `target/fuzz-rewrites/<seed>-<case>.sw`. `task fuzz:rewrites` sets
//! `FUZZ_CASES`, `FUZZ_SEED` (decimal or `0x…`), `FUZZ_ONLY=n` (case `n`
//! alone), `FUZZ_KIND` (one rewrite), `FUZZ_FILES` (the examples whose name
//! contains it, or a folder) and `FUZZ_LIMIT` (seconds a check may take). A
//! case's number means the same program whatever the count, for the same
//! filters, and unless a new example is drawn for it ([`drawn`]). A check over its limit, or over [`MEMORY`], is
//! stopped and counted apart.

mod names;
mod sites;

#[path = "../support/heap_cap.rs"]
mod heap_cap;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use stitchwort_core::budget::Budget;
use stitchwort_driver::declhash::{session_hashes, show};
use stitchwort_driver::driver::{Cache, Outcome, Session, par_map_with_at_most};
use stitchwort_driver::rewind::Mark;
use stitchwort_syntax::{Diagnostic, FileId, Severity, parse_module_and_tree};

use sites::{Kind, Program, Site};

#[global_allocator]
static ALLOCATOR: heap_cap::Counting = heap_cap::Counting;

const STACK: usize = 16 * 1024 * 1024;
const DEFAULT_CASES: u64 = 36;
const DEFAULT_SEED: u64 = 1;
/// How long one check may take, in seconds.
const DEFAULT_LIMIT: u64 = 20;
/// The most heap one check may hold beyond the library.
const MEMORY: i64 = 512 << 20;
/// Each holds the whole library.
const WORKERS: usize = 2;
/// The examples tried for one that the case's rewrite applies to.
const TRIES: usize = 12;

/// `FUZZ_<name>`, if it is set to anything.
fn setting(name: &str) -> Option<String> {
    let value = std::env::var(format!("FUZZ_{name}")).ok()?;
    let value = value.trim();
    (!value.is_empty()).then(|| value.to_string())
}

fn number(name: &str) -> Option<u64> {
    let value = setting(name)?;
    let number = match value.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => value.parse(),
    };
    Some(number.unwrap_or_else(|_| panic!("FUZZ_{name}={value} isn't a number")))
}

/// xorshift, as in `fuzz_elab.rs`.
struct Rng(u64);

impl Rng {
    fn of(seed: u64, case: u64) -> Rng {
        let mixed = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15)
            ^ (case + 1).wrapping_mul(0xD6E8_FEB8_6659_FD93);
        let mut rng = Rng(mixed | 1);
        for _ in 0..4 {
            rng.next();
        }
        rng
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// What a check of a program says of it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Checked {
    hashes: BTreeMap<String, String>,
    /// The code and the message of each warning, sorted.
    warnings: Vec<(String, String)>,
    /// The name and the end of each test, sorted.
    tests: Vec<(String, String)>,
}

enum Load {
    Accepted(Box<Checked>),
    Refused(String),
    /// Over its time or memory.
    Stopped,
}

struct Worker {
    session: Session,
    mark: Mark,
    limit: Duration,
    /// The program last checked.
    file: Option<FileId>,
}

fn worker(limit: Duration) -> Worker {
    let mut session = Session::eager_for_stack(STACK);
    session.elab.enable_navigation();
    Budget::set_cancel_hook(heap_cap::over_cap);
    (session.elab.kernel.machine.budget).set_cancel_flag(Default::default());
    let mark = session.mark();
    Worker {
        session,
        mark,
        limit,
        file: None,
    }
}

fn ended(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Passed => "passed",
        Outcome::Failed => "failed",
        Outcome::OutOfResources(_) => "ran out",
    }
}

fn said(diagnostics: &[Diagnostic]) -> Vec<(String, String)> {
    let mut all: Vec<_> = (diagnostics.iter())
        .map(|d| (d.code.to_string(), d.message.clone()))
        .collect();
    all.sort();
    all
}

impl Worker {
    /// Checks `text` as a file of its own, and leaves the session as it is
    /// then.
    fn load(&mut self, text: &str) -> Load {
        self.session.rewind(&self.mark);
        let session = &mut self.session;
        let env = &session.elab.kernel.env;
        let first = (env.datas().len(), env.defs().len());
        let earlier = session.warnings.len();
        heap_cap::start(MEMORY, Some(Instant::now() + self.limit));
        session.elab.kernel.machine.budget.watch_cancel(true);
        let loaded = session.load("rewritten.sw", text);
        session.elab.kernel.machine.budget.watch_cancel(false);
        if heap_cap::tripped() != heap_cap::Tripped::No {
            return Load::Stopped;
        }
        self.file = loaded.as_ref().ok().copied();
        if let Err(errors) = loaded {
            let errors: Vec<String> = (errors.iter())
                .filter(|d| d.severity == Severity::Error)
                .map(|d| format!("{}: {}", d.code, d.message))
                .collect();
            return Load::Refused(errors.join("\n"));
        }
        let hashes = (session_hashes(session, first).into_iter())
            .map(|d| (format!("{:?} {}", d.kind, d.name), show(d.hash)))
            .collect();
        let mut tests: Vec<_> = (session.run_tests_fast(&Cache::disabled()).into_iter())
            .map(|t| (t.name, ended(&t.outcome).to_string()))
            .collect();
        tests.sort();
        Load::Accepted(Box::new(Checked {
            hashes,
            warnings: said(&session.warnings[earlier..]),
            tests,
        }))
    }
}

/// `text` with the edits of `sites`, which don't meet.
fn rewritten(text: &str, sites: &[Site]) -> String {
    let mut edits: Vec<_> = sites.iter().flat_map(|s| &s.edits).collect();
    edits.sort_by_key(|(at, _)| (at.start, at.end));
    let mut out = String::with_capacity(text.len());
    let mut done = 0;
    for (at, new) in edits {
        out.push_str(&text[done..at.start]);
        out.push_str(new);
        done = at.end;
    }
    out.push_str(&text[done..]);
    out
}

/// `hashes` without a function's helpers (`f.%proof1`), its equations and its
/// induction principle, which follow the order of its arms: which is `f.eq1`
/// or `f.eq.alt2`, what the equation of an arm `_` assumes, and the cases of
/// `f.induct`.
fn unordered(hashes: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let derived = |name: &str| {
        name.split('.').any(|part| {
            part == "induct"
                || part.starts_with('%')
                || (part.strip_prefix("eq")).is_some_and(|n| n.chars().all(|c| c.is_ascii_digit()))
        })
    };
    (hashes.iter())
        .filter(|(name, _)| !derived(name))
        .map(|(name, hash)| (name.clone(), hash.clone()))
        .collect()
}

/// How a rewritten program differs, in what it may not.
fn difference(kind: Kind, sites: &[Site], before: &Checked, after: &Load) -> Option<String> {
    let after = match after {
        Load::Stopped => return None,
        Load::Refused(errors) => return Some(format!("refused:\n{errors}")),
        Load::Accepted(after) => after,
    };
    if kind.keeps_hashes() && sites.iter().all(|s| s.same_terms) {
        let (before, after) = match kind {
            Kind::Arms => (unordered(&before.hashes), unordered(&after.hashes)),
            _ => (before.hashes.clone(), after.hashes.clone()),
        };
        for (name, hash) in &before {
            match after.get(name) {
                None => return Some(format!("hash: `{name}` is gone")),
                Some(now) if now != hash => {
                    return Some(format!("hash: `{name}` has another: {hash} became {now}"));
                }
                Some(_) => {}
            }
        }
    }
    if before.tests != after.tests {
        return Some(format!(
            "tests: {:?} became {:?}",
            before.tests, after.tests
        ));
    }
    // That a name hides another is what `shadow` is for.
    let compared = |(code, _): &&(String, String)| {
        (kind.keeps_hints() || !code.starts_with("L-"))
            && !(kind == Kind::Shadow && code == "W-LAMBDA-SHADOW")
    };
    // In both, since the name that `shadow` gives was a definition's before.
    let warnings = |of: &Checked| {
        let mut out: Vec<_> = (of.warnings.iter())
            .filter(compared)
            .map(|(code, message)| {
                let renamed = sites.iter().filter_map(|s| s.renamed.as_ref());
                let message = renamed.fold(message.clone(), |m, (new, old)| m.replace(new, old));
                (code.clone(), message)
            })
            .collect();
        out.sort();
        out
    };
    let mut was = warnings(before);
    let now = warnings(after);
    if kind == Kind::Local {
        was = without_ended_shadows(was, &now, sites);
    }
    if was != now {
        let lost: Vec<_> = was.iter().filter(|w| !now.contains(w)).collect();
        let new: Vec<_> = now.iter().filter(|w| !was.contains(w)).collect();
        return Some(format!("warnings: lost {lost:?}, new {new:?}"));
    }
    None
}

/// `was` without the warnings that a renamed variable hides another, as far as
/// `now` has fewer of them: the new name hides nothing. One that is new is still
/// a difference.
fn without_ended_shadows(
    was: Vec<(String, String)>,
    now: &[(String, String)],
    sites: &[Site],
) -> Vec<(String, String)> {
    let of_renamed = |(code, message): &(String, String)| {
        code == "W-LAMBDA-SHADOW"
            && (sites.iter().filter_map(|s| s.renamed.as_ref()))
                .any(|(_, old)| message.contains(&format!("`{old}`")))
    };
    let mut left = now.to_vec();
    (was.into_iter())
        .filter(|w| match left.iter().position(|n| n == w) {
            Some(at) => {
                left.swap_remove(at);
                true
            }
            None => !of_renamed(w),
        })
        .collect()
}

#[test]
fn a_renamed_variable_may_end_only_its_own_shadow_warning() {
    let shadow = |name: &str| ("W-LAMBDA-SHADOW".to_string(), format!("`{name}` hides it"));
    let renamed = |old: &str| Site {
        edits: Vec::new(),
        holds: Vec::new(),
        what: String::new(),
        renamed: Some(("fresh".to_string(), old.to_string())),
        same_terms: true,
    };
    let shadows = |names: &[&str]| names.iter().map(|n| shadow(n)).collect::<Vec<_>>();
    let rows: [[&[&str]; 3]; 4] = [
        // The variables warned of before, after, and what is left to compare.
        [&["x"], &[], &[]],
        [&["x", "x"], &["x"], &["x"]],
        [&["x", "y"], &[], &["y"]],
        [&[], &["x"], &[]],
    ];
    for [was, now, left] in rows {
        let found = without_ended_shadows(shadows(was), &shadows(now), &[renamed("x")]);
        assert_eq!(found, shadows(left), "{was:?} then {now:?}");
    }
}

/// The names that a walk gives what a variable `found` holds are left alone, and
/// others are not (SW-9330).
#[test]
fn a_walk_names_things_after_the_variables_of_its_code() {
    for said in ["found", "found1", "foundFacts", "foundTwin"] {
        assert!(sites::names_what_walks(said, "found"), "{said}");
    }
    for said in ["foundling", "fount", "first", "found_"] {
        assert!(!sites::names_what_walks(said, "found"), "{said}");
    }
}

/// The first word of a [`difference`]: what shrinking keeps.
fn sort_of(difference: &str) -> &str {
    difference.split(':').next().unwrap_or(difference)
}

struct Example {
    name: String,
    text: String,
}

fn examples() -> Vec<Example> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let asked = setting("FILES").unwrap_or_default();
    let (folder, part) = match root.join(&asked) {
        folder if !asked.is_empty() && folder.is_dir() => (folder, String::new()),
        _ => (root.join("examples/accept"), asked),
    };
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&folder)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "sw"))
        .collect();
    paths.sort();
    (paths.into_iter())
        .map(|p| Example {
            name: p.file_name().unwrap().to_string_lossy().into_owned(),
            text: std::fs::read_to_string(p).unwrap(),
        })
        .filter(|e| e.name.contains(&part))
        .collect()
}

#[derive(Debug)]
enum End {
    Agreed(usize),
    /// No example of those tried has a place for it.
    Nowhere,
    /// The check of the rewritten program ran over its limits.
    Stopped(String),
    Differs(String),
}

/// The places of `kind` in `example`, and what its check says; `None` if it
/// has none, or isn't accepted alone.
fn places(worker: &mut Worker, example: &Example, kind: Kind) -> Option<(Vec<Site>, Checked)> {
    let Load::Accepted(before) = worker.load(&example.text) else {
        return None;
    };
    let session = &worker.session;
    let file = worker.file?;
    let nav = (session.elab).navigation_index_for(&|span, _| span.file == file, &|f| f == file);
    let (_, errors, tree) = parse_module_and_tree(file, &example.text, STACK);
    if !errors.is_empty() {
        return None;
    }
    let program = Program {
        text: &example.text,
        file,
        tree: &tree,
        nav: &nav,
    };
    let mut sites = program.sites(kind);
    // A definition is named after a local function, `outer.go`, and after a
    // parameter with a default, `f.start%default`.
    let of_a_function = |old: &str| {
        (before.hashes.keys())
            .any(|name| (name.split('.').skip(2)).any(|part| part.split('%').next() == Some(old)))
    };
    sites.retain(|s| (s.renamed.as_ref()).is_none_or(|(_, old)| !of_a_function(old)));
    (!sites.is_empty()).then_some((sites, *before))
}

/// Some of `sites`, none of which meets another: as many as there are, or one
/// to three.
fn chosen(mut sites: Vec<Site>, rng: &mut Rng) -> Vec<Site> {
    for i in (1..sites.len()).rev() {
        sites.swap(i, rng.below(i + 1));
    }
    let most = match rng.below(2) {
        0 => usize::MAX,
        _ => 1 + rng.below(3),
    };
    let mut out: Vec<Site> = Vec::new();
    for site in sites {
        if out.len() == most {
            break;
        }
        if !out.iter().any(|s| s.meets(&site)) {
            out.push(site);
        }
    }
    out
}

/// The example whose name is least with `draw` mixed in, so that a new example
/// changes only the cases it is drawn for: picked by its place in the list, each
/// new one would change them all, and a run that passed may then meet a fault
/// that is as old as the compiler (SW-9316).
fn drawn(examples: &[Example], draw: u64) -> Option<&Example> {
    examples.iter().min_by_key(|e| mixed(&e.name, draw))
}

fn mixed(name: &str, draw: u64) -> u64 {
    let mut mixed = draw;
    for byte in name.bytes() {
        mixed = (mixed ^ u64::from(byte)).wrapping_mul(0x0100_0000_01B3);
    }
    Rng::of(mixed, 0).next()
}

fn case(worker: &mut Worker, examples: &[Example], seed: u64, case: u64, kinds: &[Kind]) -> End {
    let mut rng = Rng::of(seed, case);
    let kind = kinds[(case % kinds.len() as u64) as usize];
    let found = (0..TRIES).find_map(|_| {
        let example = drawn(examples, rng.next())?;
        let (sites, before) = places(worker, example, kind)?;
        Some((example, sites, before))
    });
    let Some((example, sites, before)) = found else {
        return End::Nowhere;
    };
    let mut sites = chosen(sites, &mut rng);
    // Before it is checked, so that a crash or a hang has a name.
    eprintln!(
        "case {case}: `{}` in {} place(s) of {}",
        kind.name(),
        sites.len(),
        example.name
    );
    let mut try_with = |sites: &[Site]| {
        let load = worker.load(&rewritten(&example.text, sites));
        let stopped = matches!(load, Load::Stopped);
        (difference(kind, sites, &before, &load), stopped)
    };
    let count = sites.len();
    let mut shown = match try_with(&sites) {
        (Some(difference), _) => difference,
        (None, true) => return End::Stopped(format!("case {case}: {}", example.name)),
        (None, false) => return End::Agreed(count),
    };
    let same = |now: &Option<String>, shown: &str| {
        (now.as_ref()).is_some_and(|now| sort_of(now) == sort_of(shown))
    };
    let alone = (sites.iter()).find_map(|site| {
        let one = vec![site.clone()];
        let (now, _) = try_with(&one);
        same(&now, &shown).then(|| (one, now.unwrap_or_default()))
    });
    match alone {
        Some((one, now)) => (sites, shown) = (one, now),
        None => {
            let mut i = 0;
            while i < sites.len() && sites.len() > 1 {
                let mut fewer = sites.clone();
                fewer.remove(i);
                let (now, _) = try_with(&fewer);
                match same(&now, &shown) {
                    true => (sites, shown) = (fewer, now.unwrap_or_default()),
                    false => i += 1,
                }
            }
        }
    }
    let program = rewritten(&example.text, &sites);
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/fuzz-rewrites");
    let path = folder.join(format!("{seed}-{case}.sw"));
    let _ = std::fs::create_dir_all(&folder);
    let _ = std::fs::write(&path, program);
    let what: Vec<&str> = sites.iter().map(|s| s.what.as_str()).collect();
    let report = format!(
        "case {case} of seed {seed}, `{}` in {}: {}\n{shown}\nthe program: {}",
        kind.name(),
        example.name,
        what.join("; "),
        path.display()
    );
    eprintln!("{report}");
    End::Differs(report)
}

#[test]
fn rewrites_that_mean_the_same_change_nothing() {
    let examples = examples();
    assert!(!examples.is_empty(), "no example is named so");
    let asked = number("CASES");
    let seed = number("SEED").unwrap_or(DEFAULT_SEED);
    let limit = Duration::from_secs(number("LIMIT").unwrap_or(DEFAULT_LIMIT));
    let named = setting("KIND");
    let kinds: Vec<Kind> = (Kind::ALL.into_iter())
        .filter(|k| named.as_ref().is_none_or(|n| n == k.name()))
        .collect();
    assert!(!kinds.is_empty(), "no rewrite is named so");
    let cases: Vec<u64> = match number("ONLY") {
        Some(case) => vec![case],
        None => (0..asked.unwrap_or(DEFAULT_CASES)).collect(),
    };
    let start = Instant::now();
    let ends = par_map_with_at_most(
        STACK,
        WORKERS,
        &cases,
        || worker(limit),
        |worker, &n| (n, case(worker, &examples, seed, n, &kinds)),
    );
    let mut table: BTreeMap<Kind, [usize; 5]> = BTreeMap::new();
    let mut failures = Vec::new();
    for (n, end) in &ends {
        let row = table
            .entry(kinds[(n % kinds.len() as u64) as usize])
            .or_default();
        match end {
            End::Agreed(places) => {
                row[0] += 1;
                row[1] += places;
            }
            End::Nowhere => row[2] += 1,
            End::Stopped(what) => {
                eprintln!("over its time or memory: {what}");
                row[3] += 1;
            }
            End::Differs(report) => {
                row[4] += 1;
                failures.push(report.as_str());
            }
        }
    }
    eprintln!(
        "{} cases of seed {seed} in {:.1} s",
        cases.len(),
        start.elapsed().as_secs_f64()
    );
    for (kind, [agreed, places, nowhere, stopped, differs]) in &table {
        eprintln!(
            "  {:<9} {agreed} agreed ({places} places), {differs} differ, {stopped} stopped, \
             {nowhere} found no place",
            kind.name()
        );
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
