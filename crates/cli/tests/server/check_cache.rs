//! The check cache (docs/proposals/check-cache.md) end to end, with the
//! built command: what `stitchwort check --index` prints (the navigation
//! index the editor reads, and the diagnostics) is byte for byte the same
//! from a warm cache as without one, and `stitchwort test` from a warm cache
//! neither elaborates nor runs anything.
//!
//! The canonical dump of the elaborator is compared in
//! `crates/driver/tests/projects/check_cache.rs`; this checks what the user sees.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use stitchwort_cli::driver::{all_tier, par_map, tier_sample_by};

use crate::library::RunCache;

/// A new, empty directory.
fn temp_dir(name: &str) -> PathBuf {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "stitchwort-cli-check-cache-{name}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Runs the built command with `env` added. The debug switch is the test's
/// to set, not the caller's: the all tier's environment can have it on,
/// which would print `check cache:` lines in runs that expect none.
fn stitchwort(args: &[&str], env: &[(&str, &str)]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .env_remove("STITCHWORT_CACHE_DEBUG")
        .args(args)
        .envs(env.iter().copied())
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
}

/// Standard error without the cache's shadow counts line (`check cache
/// shadow: …`), which the all tier's environment can turn on: it is a
/// diagnostic with timings, not part of what `check` prints.
fn without_own_notes(stderr: &[u8]) -> String {
    String::from_utf8_lossy(stderr)
        .lines()
        .filter(|l| !l.starts_with("check cache shadow: "))
        // Progress of a long check, an error told early, and why checking the
        // library takes a while: by the clock.
        .filter(|l| !l.starts_with("note: still checking "))
        .filter(|l| !(l.starts_with("note: found ") && l.contains("still checking")))
        .filter(|l| !l.starts_with("note: checking the parts of the standard library "))
        .filter(|l| !l.ends_with(" standard library files this needs are ready"))
        .map(|l| format!("{l}\n"))
        .collect()
}

/// What a run printed, and how it ended.
fn shown(output: &Output) -> String {
    format!(
        "status {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        without_own_notes(&output.stderr)
    )
}

/// The first line where two texts differ.
fn first_difference(a: &str, b: &str) -> String {
    for (i, (x, y)) in a.lines().zip(b.lines()).enumerate() {
        if x != y {
            let cut = |s: &str| s.chars().take(300).collect::<String>();
            return format!("line {i}:\n  fresh: {}\n  warm:  {}", cut(x), cut(y));
        }
    }
    format!(
        "one is a prefix of the other ({} and {} lines)",
        a.lines().count(),
        b.lines().count()
    )
}

/// Each namespace's entry in a cache directory, by namespace: its key.
fn namespace_entry_keys(cache: &Path) -> std::collections::BTreeMap<String, String> {
    let mut found = std::collections::BTreeMap::new();
    for entry in std::fs::read_dir(cache.join("check")).unwrap().flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if let Some((_, rest)) = name.split_once("-ns.")
            && let Some((unit, key)) = rest.rsplit_once('-')
        {
            found.insert(unit.to_string(), key.to_string());
        }
    }
    found
}

/// The namespace entries in a cache directory.
fn namespace_entries(cache: &Path) -> usize {
    std::fs::read_dir(cache.join("check")).map_or(0, |entries| {
        entries
            .flatten()
            .filter(|e| e.file_name().to_string_lossy().contains("-ns."))
            .count()
    })
}

/// `check --index -` of `project` (and `namespaces` of it, if any) gives
/// the same output without a cache, writing one, and reading it. The run
/// without a cache has one job: several pass their results on as entries,
/// so it would read entries too, and hide a difference that reading makes.
fn assert_index_unchanged(project: &Path, cache: &Path, namespaces: &[&str]) -> Output {
    let root = project.to_str().unwrap();
    let cache_dir = cache.to_str().unwrap();
    let mut args = vec!["check", "--index", "-", "--project", root];
    args.extend(namespaces);
    let mut fresh_args = args.clone();
    fresh_args.extend(["--no-cache", "--jobs", "1"]);
    let mut cached_args = args.clone();
    cached_args.extend(["--cache-dir", cache_dir]);
    let fresh = stitchwort(&fresh_args, &[]);
    let cold = stitchwort(&cached_args, &[]);
    let warm = stitchwort(&cached_args, &[]);
    let name = format!("{} {namespaces:?}", project.display());
    for (what, run) in [("cold", &cold), ("warm", &warm)] {
        assert!(
            shown(run) == shown(&fresh),
            "{name}: the {what} run printed something else: {}",
            first_difference(&shown(&fresh), &shown(run))
        );
    }
    warm
}

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

/// Every example project, accepted and rejected. Outside the slow tier,
/// about every fourth, chosen by name (a fixed sample).
fn example_projects() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    for kind in ["accept", "reject"] {
        let root = examples_dir().join("projects").join(kind);
        let mut found: Vec<PathBuf> = std::fs::read_dir(&root)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.is_dir())
            .collect();
        found.sort();
        dirs.extend(found);
    }
    assert!(!dirs.is_empty());
    tier_sample_by(dirs, 4, |dir| dir.file_name().unwrap().to_str().unwrap())
}

#[test]
fn the_index_is_the_same_from_the_cache_for_the_example_projects() {
    let projects = example_projects();
    par_map(1024 * 1024, &projects, |project| {
        // The library's entries, which another project's run may have
        // written, and none of a project's.
        let cache = RunCache::new();
        let warm = assert_index_unchanged(project, cache.dir(), &[]);
        if warm.status.success() {
            assert!(
                namespace_entries(cache.dir()) > 0,
                "{}: no namespace was cached",
                project.display()
            );
        }
    });
}

/// An import of a name its own namespace declares (`import Kind.Size
/// (width)` beside a type `Kind`) goes to that declaration, whether the
/// namespace is elaborated or read from the cache. Elaborated by one job:
/// several pass their results on as entries, which are then read. Always
/// checked, unlike the sample of the example projects.
#[test]
fn an_import_of_the_namespaces_own_name_is_in_the_index_with_and_without_the_cache() {
    let shared = examples_dir().join("projects/accept/import-beside-same-named");
    // A name of a later file of the namespace, and one imported under
    // another name.
    let files = temp_dir("own-import-project");
    std::fs::create_dir_all(files.join("src/Desk")).unwrap();
    let write = |path: &str, text: &str| std::fs::write(files.join(path), text).unwrap();
    write("stitchwort.yaml", "sources: [src]\n");
    write(
        "src/Desk/Area.sw",
        "namespace Desk\n\nimport Std (Nat)\nimport Kind.Size (width, depth as deep)\n\n\
         def area: Nat := width * deep\n",
    );
    write(
        "src/Desk/Kind.sw",
        "namespace Desk\n\nimport Std (Nat)\n\ntype Kind = | Small | Large\n\n\
         def Kind.Size.width: Nat := 2\n\ndef Kind.Size.depth: Nat := 3\n",
    );
    let width = "Desk.Kind.Size.width";
    let depth = "Desk.Kind.Size.depth";
    /// An import item: its columns on line 4, and what it names.
    type Item<'a> = (u64, u64, &'a str);
    let cases: [(&Path, &str, &[Item]); 2] = [
        (&shared, "src/desk.sw", &[(18, 23, width)]),
        (
            &files,
            "src/Desk/Area.sw",
            &[(18, 23, width), (25, 30, depth), (34, 38, depth)],
        ),
    ];
    for (project, file, items) in cases {
        let cache = temp_dir("own-import");
        let root = project.to_str().unwrap();
        let check = |more: &[&str]| {
            let mut args = vec!["check", "--index", "-", "--jobs", "1", "--project", root];
            args.extend(more);
            stitchwort(&args, &[])
        };
        let cached = ["--cache-dir", cache.to_str().unwrap()];
        let runs = [
            ("fresh", check(&["--no-cache"])),
            ("cold", check(&cached)),
            ("warm", check(&cached)),
        ];
        assert!(namespace_entries(&cache) > 0, "{root}: nothing was cached");
        for (what, run) in &runs {
            assert!(run.status.success(), "{root}, {what}: {}", shown(run));
            let index: serde_json::Value = serde_json::from_slice(&run.stdout).unwrap();
            let at = (index["files"].as_array().unwrap().iter())
                .position(|f| f["path"] == file)
                .unwrap();
            let found: Vec<Item> = (index["refs"].as_array().unwrap().iter())
                .filter(|r| r["file"] == at && r["range"][0] == 3)
                .map(|r| {
                    let symbol = r["symbol"].as_u64().unwrap() as usize;
                    (
                        r["range"][1].as_u64().unwrap(),
                        r["range"][3].as_u64().unwrap(),
                        index["symbols"][symbol]["name"].as_str().unwrap(),
                    )
                })
                .collect();
            assert_eq!(found, items, "{root}, {what}: the import's names");
        }
        let fresh = shown(&runs[0].1);
        for (what, run) in &runs[1..] {
            assert!(
                shown(run) == fresh,
                "{root}: the {what} run printed something else: {}",
                first_difference(&fresh, &shown(run))
            );
        }
        let _ = std::fs::remove_dir_all(&cache);
    }
    let _ = std::fs::remove_dir_all(&files);
}

/// `aoc`, as the editor checks it: the whole project on opening, then one
/// namespace on each save (`editors/vscode/extension.js`).
#[test]
fn the_index_is_the_same_from_the_cache_for_aoc() {
    if !all_tier("the_index_is_the_same_from_the_cache_for_aoc") {
        return;
    }
    let aoc = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let cache = temp_dir("aoc");
    assert_index_unchanged(&aoc, &cache, &[]);
    let whole = namespace_entries(&cache);
    assert!(whole > 10, "{whole} namespaces cached");
    // A namespace on its own, from the entries the whole project wrote:
    // nothing more is written.
    assert_index_unchanged(&aoc, &cache, &["Aoc.Year2025.Day05"]);
    assert_eq!(namespace_entries(&cache), whole);
    let _ = std::fs::remove_dir_all(&cache);
}

/// One command writes the cache and another reads it (SW-255): `check`
/// then `run`, `run` then `check`, and so on. Each prints what it prints
/// without a cache. `A` loads `std/Fin/Fin.sw` before `B` in a whole
/// project check; `run B.main` checks only `B`, which then has to load it
/// itself.
#[test]
fn commands_share_one_cache() {
    let project = temp_dir("commands-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    write(
        "src/A.sw",
        "namespace A\nimport Std (Fin)\n\ndef two: Fin 3 := Fin.ofNat 2\n",
    );
    write(
        "src/B/B.sw",
        "namespace B\nimport Std (Fin, IO)\n\ndef three: Fin 4 := Fin.ofNat 3\n\n\
         def main(): {IO} () := IO.print \"three is ${three}\"\n",
    );
    write(
        "src/B/Tests/Tests.sw",
        "namespace B.Tests\nimport B (three)\nimport Std (Fin)\n\n\
         test \"three\" := Fin.toNat three == 3\n",
    );
    write(
        "src/B/Proofs/Proofs.sw",
        "namespace B.Proofs\nimport B (three)\nimport Std (Fin)\n\n\
         theorem threeIsThree: Fin.toNat three = 3 := byComputing\n",
    );
    let root = project.to_str().unwrap();
    let command = |words: &[&str]| -> Vec<String> {
        let mut args: Vec<String> = words.iter().map(|w| w.to_string()).collect();
        args.extend(["--project".to_string(), root.to_string()]);
        args
    };
    let check = command(&["check"]);
    let check_b = command(&["check", "B"]);
    let check_tests = command(&["check", "B.Tests"]);
    let run = command(&["run", "B.main"]);
    let test = command(&["test"]);
    let run_args = |args: &[String], extra: &[&str]| {
        let mut all: Vec<&str> = args.iter().map(String::as_str).collect();
        all.extend(extra);
        stitchwort(&all, &[])
    };
    let fresh = |args: &[String]| shown(&run_args(args, &["--no-cache"]));
    let ran = fresh(&run);
    assert!(ran.contains("three is 3"), "{ran}");
    for args in [&check, &test] {
        let out = fresh(args);
        assert!(out.starts_with("status Some(0)"), "{out}");
    }
    for sequence in [
        [&check, &run],
        [&check, &test],
        [&run, &check],
        [&check_b, &run],
        [&check_tests, &run],
        [&run, &test],
        [&test, &run],
    ] {
        let cache = temp_dir("commands-cache");
        let cache_dir = cache.to_str().unwrap();
        // The commands without `--project`.
        let words = |args: &[String]| args[..args.len() - 2].join(" ");
        let what = sequence.map(|args| words(args)).join(", then ");
        for args in sequence {
            let cached = shown(&run_args(args, &["--cache-dir", cache_dir]));
            let expected = fresh(args);
            assert!(
                cached == expected,
                "{what}: `{}` printed something else from the cache: {}",
                words(args),
                first_difference(&expected, &cached)
            );
        }
        let _ = std::fs::remove_dir_all(&cache);
    }
    let _ = std::fs::remove_dir_all(&project);
}

/// `stitchwort test` from a warm cache loads the namespaces from the check
/// cache and the results from the test cache.
#[test]
fn a_warm_test_run_elaborates_and_runs_nothing() {
    let project = temp_dir("test-project");
    std::fs::write(project.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::create_dir_all(project.join("src")).unwrap();
    std::fs::write(
        project.join("src/Lib.sw"),
        "namespace Lib\n\ndef double (n: Nat): Nat := n + n\n\ntest \"double\" := double 2 == 4\n",
    )
    .unwrap();
    std::fs::write(
        project.join("src/App.sw"),
        "namespace App\n\nimport Lib (double)\n\ntest \"twice\" := double (double 1) == 4\n",
    )
    .unwrap();
    let cache = temp_dir("test-cache");
    let args = [
        "test",
        "--project",
        project.to_str().unwrap(),
        "--cache-dir",
        cache.to_str().unwrap(),
    ];
    let timings = [("STITCHWORT_TIMINGS", "1")];
    let cold = stitchwort(&args, &timings);
    assert!(cold.status.success(), "{}", shown(&cold));
    let out = String::from_utf8_lossy(&cold.stdout).to_string();
    assert!(
        out.contains("2 test(s): 2 passed, 0 failed (0 from the cache)"),
        "{out}"
    );
    let warm = stitchwort(&args, &timings);
    assert!(warm.status.success(), "{}", shown(&warm));
    let out = String::from_utf8_lossy(&warm.stdout).to_string();
    assert!(
        out.contains("2 test(s): 2 passed, 0 failed (2 from the cache)"),
        "{out}"
    );
    let err = String::from_utf8_lossy(&warm.stderr).to_string();
    for ns in ["Lib", "App"] {
        assert!(err.contains(&format!("{ns} (cached)")), "{err}");
    }
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

// ---- A plain `check` leaves out what it doesn't need (SW-1193) ------------

/// `check` of `project` with a cache in `cache`: with `skip`, as it runs
/// by default (it reports the namespaces it doesn't need to load from their
/// entries); without, as `STITCHWORT_SKIP_UNNEEDED=0` (it loads them all).
fn plain_check(project: &Path, cache: &Path, skip: bool, debug: bool) -> Output {
    // One job: these tests are about what the one-job check leaves out; a
    // fill with several jobs would write entries first (SW-4805).
    let mut env = vec![
        ("STITCHWORT_SKIP_UNNEEDED", if skip { "1" } else { "0" }),
        ("STITCHWORT_JOBS", "1"),
    ];
    if debug {
        env.push(("STITCHWORT_CACHE_DEBUG", "1"));
    }
    stitchwort(
        &[
            "check",
            "--project",
            project.to_str().unwrap(),
            "--cache-dir",
            cache.to_str().unwrap(),
        ],
        &env,
    )
}

/// `STITCHWORT_CACHE_DEBUG` is a switch, not a presence test: `0` leaves
/// the `check cache:` lines off and `1` turns them on (SW-4838).
#[test]
fn cache_debug_reads_its_value() {
    let project = temp_dir("debug-value-project");
    let cache = temp_dir("debug-value-cache");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/A.sw", "namespace A\n\ndef one: Nat := 1\n"),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    let run = |value: &str| {
        let out = stitchwort(
            &[
                "check",
                "--project",
                project.to_str().unwrap(),
                "--cache-dir",
                cache.to_str().unwrap(),
            ],
            &[("STITCHWORT_CACHE_DEBUG", value), ("STITCHWORT_JOBS", "1")],
        );
        assert!(out.status.success(), "{}", shown(&out));
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let off = run("0");
    assert!(!off.contains("check cache:"), "{off}");
    let on = run("1");
    assert!(on.contains("check cache:"), "{on}");
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `check --recheck` says what it did: after a cold run, the core (SW-4814)
/// and every namespace are checked again by the kernel from their entries,
/// and no namespace is reported as left out unloaded; with nothing to check
/// again it says so, which must not look like an audit that passed.
#[test]
fn check_recheck_says_what_it_checked_again() {
    let project = temp_dir("recheck-project");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/A.sw", "namespace A\n\ndef one: Nat := 1\n"),
        (
            "src/B.sw",
            "namespace B\nimport A (one)\n\ndef two: Nat := one + one\n",
        ),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    let cache = temp_dir("recheck-cache");
    let run = |cache: &Path| {
        stitchwort(
            &[
                "check",
                "--project",
                project.to_str().unwrap(),
                "--cache-dir",
                cache.to_str().unwrap(),
                "--recheck",
            ],
            &[("STITCHWORT_CACHE_DEBUG", "1")],
        )
    };
    let nothing = run(&cache);
    let err = String::from_utf8_lossy(&nothing.stderr).into_owned();
    assert!(nothing.status.success(), "{}", shown(&nothing));
    assert!(
        err.contains("checked again by this kernel: nothing"),
        "{err}"
    );
    let again = run(&cache);
    let err = String::from_utf8_lossy(&again.stderr).into_owned();
    assert!(again.status.success(), "{}", shown(&again));
    assert!(
        err.contains(
            "checked again by this kernel, without elaborating: the core and 2 namespaces"
        ),
        "{err}"
    );
    assert!(skipped(&again).is_empty(), "{err}");
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `check --jobs 4` (docs/proposals/parallel-checking.md §9) prints what
/// one job prints, cold and with `--no-cache`, and runs one job, saying why
/// under `--timings`, with `--recheck`.
#[test]
fn check_jobs_prints_what_one_job_does_and_one_job_for_recheck() {
    let project =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../driver/tests/projects/parallel/par_project");
    let project = project.to_str().unwrap();
    let run = |cache: Option<&Path>, extra: &[&str]| {
        let mut args = vec!["check", "--project", project];
        match cache {
            Some(cache) => args.extend(["--cache-dir", cache.to_str().unwrap()]),
            None => args.push("--no-cache"),
        }
        args.extend(extra);
        stitchwort(&args, &[])
    };
    let one = temp_dir("jobs-one");
    let four = temp_dir("jobs-four");
    let sequential = run(Some(&one), &[]);
    assert!(sequential.status.success(), "{}", shown(&sequential));
    let parallel = run(Some(&four), &["--jobs", "4"]);
    assert_eq!(shown(&sequential), shown(&parallel));
    assert_eq!(namespace_entry_keys(&one), namespace_entry_keys(&four));
    let uncached = run(None, &[]);
    let uncached_parallel = run(None, &["-j", "4"]);
    assert_eq!(shown(&uncached), shown(&uncached_parallel));
    let cold = temp_dir("jobs-recheck");
    let recheck = run(Some(&cold), &["--recheck", "--jobs", "4", "--timings"]);
    let err = String::from_utf8_lossy(&recheck.stderr).into_owned();
    assert!(recheck.status.success(), "{}", shown(&recheck));
    assert!(err.contains("one job: --recheck"), "{err}");
    let timed = temp_dir("jobs-timed");
    let filled = run(Some(&timed), &["--jobs", "4", "--timings"]);
    let err = String::from_utf8_lossy(&filled.stderr).into_owned();
    assert!(
        err.contains("with 4 jobs") && err.contains("filled"),
        "{err}"
    );
    for dir in [one, four, cold, timed] {
        let _ = std::fs::remove_dir_all(dir);
    }
}

/// `check --jobs 4` of what the last check read (the project's files, the
/// library, the build) starts no worker, not even the first, whose session
/// would only plan what the check after it plans again (SW-4820); a changed
/// file under several namespaces still starts them.
#[test]
fn check_jobs_starts_no_worker_when_nothing_changed_since_the_last_check() {
    let project = temp_dir("jobs-unchanged-project");
    copy_dir(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../driver/tests/projects/parallel/par_project"),
        &project,
    );
    let cache = temp_dir("jobs-unchanged-cache");
    let run = || {
        let output = stitchwort(
            &[
                "check",
                "--project",
                project.to_str().unwrap(),
                "--cache-dir",
                cache.to_str().unwrap(),
                "--jobs",
                "4",
                "--timings",
            ],
            &[],
        );
        assert!(output.status.success(), "{}", shown(&output));
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    let unchanged = "one job: nothing changed since the last check";
    let cold = run();
    assert!(
        cold.contains("with 4 jobs") && cold.contains("filled"),
        "{cold}"
    );
    let warm = run();
    assert!(warm.contains(unchanged), "{warm}");
    // Everything above `Par.Base` misses.
    let base = project.join("src/Par/Base.sw");
    let text = std::fs::read_to_string(&base).unwrap();
    std::fs::write(&base, text.replace(":= 3", ":= 5")).unwrap();
    let edited = run();
    assert!(
        edited.contains("filled") && !edited.contains(unchanged),
        "{edited}"
    );
    let again = run();
    assert!(again.contains(unchanged), "{again}");
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

/// With no `--jobs` and no `STITCHWORT_JOBS`, `check` runs `auto` workers
/// (D3742): more than one on a machine with several cores. `STITCHWORT_JOBS=1`
/// gives one job.
#[test]
fn check_runs_auto_jobs_by_default_and_one_with_the_variable() {
    if std::thread::available_parallelism().map_or(1, |n| n.get()) < 2 {
        return;
    }
    let project =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../driver/tests/projects/parallel/par_project");
    let run = |jobs: Option<&str>| {
        let cache = temp_dir("jobs-default");
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command
            .args(["check", "--project", project.to_str().unwrap()])
            .args(["--cache-dir", cache.to_str().unwrap(), "--timings"])
            .env_remove("STITCHWORT_JOBS")
            .stdin(Stdio::null());
        if let Some(jobs) = jobs {
            command.env("STITCHWORT_JOBS", jobs);
        }
        let output = command.output().expect("run stitchwort");
        let _ = std::fs::remove_dir_all(cache);
        assert!(output.status.success(), "{}", shown(&output));
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    let jobs_of = |err: &str| {
        let line = err
            .lines()
            .find(|l| l.starts_with("wall ") && l.contains(" jobs;"))?;
        line.split(" with ")
            .nth(1)?
            .split(" jobs")
            .next()?
            .parse::<usize>()
            .ok()
    };
    let default = run(None);
    assert!(jobs_of(&default).is_some_and(|n| n > 1), "{default}");
    let one = run(Some("1"));
    assert_eq!(jobs_of(&one), None, "{one}");
}

/// `check --no-cache --jobs 4` of a project with one namespace, so no fill
/// runs, does what one job does and encodes no entries for a store nothing
/// reads (SW-4725).
#[test]
fn no_cache_jobs_of_one_namespace_encodes_nothing() {
    let project = temp_dir("no-cache-one");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/A.sw", "namespace A\n\ndef one: Nat := 1\n"),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    let run = |extra: &[&str]| {
        let mut args = vec![
            "check",
            "--project",
            project.to_str().unwrap(),
            "--no-cache",
        ];
        args.extend(extra);
        stitchwort(&args, &[("STITCHWORT_CACHE_DEBUG", "1")])
    };
    let sequential = run(&[]);
    let parallel = run(&["--jobs", "4"]);
    assert!(parallel.status.success(), "{}", shown(&parallel));
    assert_eq!(shown(&sequential), shown(&parallel));
    let err = String::from_utf8_lossy(&parallel.stderr).into_owned();
    assert!(!err.contains("check cache:"), "{err}");
    let _ = std::fs::remove_dir_all(&project);
}

/// Under `STITCHWORT_CACHE_DEBUG`, a namespace replayed from its entry has
/// a line, as one written, missed or (with the default skipping) left out
/// has (SW-4712).
#[test]
fn cache_debug_says_which_namespaces_were_replayed_and_which_left_out() {
    let project = temp_dir("debug-project");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/A.sw", "namespace A\n\ndef one: Nat := 1\n"),
        (
            "src/B.sw",
            "namespace B\nimport A (one)\n\ndef two: Nat := one + one\n",
        ),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    let cache = temp_dir("debug-cache");
    let lines = |output: &Output| -> Vec<String> {
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter_map(|l| l.strip_prefix("check cache: ").map(str::to_string))
            .collect()
    };
    let cold = plain_check(&project, &cache, false, true);
    assert!(cold.status.success(), "{}", shown(&cold));
    assert!(
        lines(&cold).iter().any(|l| l.starts_with("A: written")),
        "{:?}",
        lines(&cold)
    );
    let loaded = plain_check(&project, &cache, false, true);
    let lines_loaded = lines(&loaded);
    for ns in ["A", "B"] {
        assert!(
            lines_loaded.contains(&format!("{ns}: replayed from its entry")),
            "{lines_loaded:?}"
        );
    }
    let left_out = plain_check(&project, &cache, true, true);
    assert!(!skipped(&left_out).is_empty(), "{:?}", lines(&left_out));
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

/// Under `STITCHWORT_CACHE_DEBUG`, the core says whether its entry was used:
/// a miss on the first run and a hit on the next (SW-4846).
#[test]
fn cache_debug_says_when_the_core_came_from_its_entry() {
    let project = temp_dir("debug-core-project");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/A.sw", "namespace A\n\ndef one: Nat := 1\n"),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    let cache = temp_dir("debug-core-cache");
    let lines = |output: &Output| -> Vec<String> {
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter_map(|l| l.strip_prefix("check cache: ").map(str::to_string))
            .collect()
    };
    let cold = plain_check(&project, &cache, false, true);
    assert!(cold.status.success(), "{}", shown(&cold));
    assert!(
        lines(&cold).contains(&"the core: a miss: no entry".to_string()),
        "{:?}",
        lines(&cold)
    );
    let warm = plain_check(&project, &cache, false, true);
    assert!(warm.status.success(), "{}", shown(&warm));
    assert!(
        lines(&warm).contains(&"the core: loaded from its entry".to_string()),
        "{:?}",
        lines(&warm)
    );
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

/// Under `STITCHWORT_CACHE_DEBUG`, an elaborated namespace's line is
/// followed by the inputs its key was built from: its own source hash and
/// each dependency's name and digest (SW-4804). After a dependency changes,
/// the dependent namespace's dependency line carries that dependency's new
/// digest.
#[test]
fn cache_debug_says_what_an_elaborated_namespaces_key_was_built_from() {
    let project = temp_dir("debug-inputs-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    write("src/A.sw", "namespace A\n\ndef one: Nat := 1\n");
    write(
        "src/B.sw",
        "namespace B\nimport A (one)\n\ndef two: Nat := one + one\n",
    );
    let cache = temp_dir("debug-inputs-cache");
    let lines = |output: &Output| -> Vec<String> {
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter_map(|l| l.strip_prefix("check cache: ").map(str::to_string))
            .collect()
    };
    let cold = plain_check(&project, &cache, false, true);
    assert!(cold.status.success(), "{}", shown(&cold));
    let warm = plain_check(&project, &cache, false, true);
    assert!(warm.status.success(), "{}", shown(&warm));
    write("src/A.sw", "namespace A\n\ndef one: Nat := 2\n");
    let edited = plain_check(&project, &cache, false, true);
    assert!(edited.status.success(), "{}", shown(&edited));
    let all = lines(&edited);
    let after = |ns: &str| -> Vec<String> {
        let start = all
            .iter()
            .position(|l| *l == format!("{ns}: elaborated"))
            .unwrap_or_else(|| panic!("no `{ns}: elaborated` in {all:?}"));
        (all[start + 1..].iter())
            .take_while(|l| l.starts_with("  "))
            .cloned()
            .collect()
    };
    let a = after("A");
    assert!(
        a.iter().any(|l| l.starts_with("  source ")),
        "A's source hash: {a:?}"
    );
    let b = after("B");
    assert!(
        b.iter().any(|l| l.starts_with("  source ")),
        "B's source hash: {b:?}"
    );
    let digest = all
        .iter()
        .find_map(|l| l.strip_prefix("A: written, digest "))
        .and_then(|rest| rest.split(',').next())
        .unwrap_or_else(|| panic!("no `A: written, digest` in {all:?}"));
    assert!(
        b.contains(&format!("  A: digest {digest}, imported names 1")),
        "B's inputs after editing A: {b:?}"
    );
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

/// The "written" line of a debug run says how much of the entry is proofs
/// (SW-4729): a namespace with a long sealed theorem has a proofs share well
/// above a namespace of definitions, and the parts add up to at most the
/// entry.
#[test]
fn cache_debug_reports_the_proofs_share_of_an_entry() {
    let project = temp_dir("share-project");
    let proof = "(n: Nat): n + 0 = n + 0 := byComputing";
    let theorems: String = (0..20)
        .map(|i| format!("theorem same{i} {proof}\n\n"))
        .collect();
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n".to_string()),
        (
            "src/Defs.sw",
            "namespace Defs\n\ndef one: Nat := 1\n".to_string(),
        ),
        ("src/Proofs.sw", format!("namespace Proofs\n\n{theorems}")),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    let cache = temp_dir("share-cache");
    let cold = plain_check(&project, &cache, false, true);
    assert!(cold.status.success(), "{}", shown(&cold));
    let err = String::from_utf8_lossy(&cold.stderr).into_owned();
    // "entry N bytes, M nodes: proofs P bytes (X%), ..."
    let share = |ns: &str| -> (usize, usize) {
        let line = err
            .lines()
            .find(|l| l.starts_with(&format!("check cache: {ns}: written")))
            .unwrap_or_else(|| panic!("no written line for {ns}: {err}"));
        let number = |after: &str| -> usize {
            let rest = line.split(after).nth(1).unwrap_or_else(|| panic!("{line}"));
            let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
            digits.parse().unwrap_or_else(|_| panic!("{line}"))
        };
        (number("entry "), number("proofs "))
    };
    let (defs_entry, defs_proofs) = share("Defs");
    let (proofs_entry, proofs_proofs) = share("Proofs");
    assert!(defs_entry > 0 && proofs_entry > defs_entry, "{err}");
    assert!(
        proofs_proofs <= proofs_entry && defs_proofs <= defs_entry,
        "{err}"
    );
    assert!(proofs_proofs * 5 > proofs_entry, "proofs under 20%: {err}");
    assert!(defs_proofs * 5 < defs_entry, "proofs over 20%: {err}");
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
}

/// The namespaces a debug run of [`plain_check`] says it didn't load.
fn skipped(output: &Output) -> Vec<String> {
    let mut names: Vec<String> = String::from_utf8_lossy(&output.stderr)
        .lines()
        .filter_map(|l| {
            l.strip_prefix("check cache: ")?
                .strip_suffix(": reported from its entry, not loaded")
                .map(str::to_string)
        })
        .collect();
    names.sort();
    names
}

/// Runs a plain `check` of `project` with and without leaving out the
/// namespaces it doesn't need, each with its own cache, and asserts they
/// print the same. The namespaces left out.
fn assert_skipping_unchanged(
    project: &Path,
    skipping: &Path,
    loading: &Path,
    what: &str,
) -> Vec<String> {
    let with = plain_check(project, skipping, true, true);
    let without = plain_check(project, loading, false, false);
    let left_out = skipped(&with);
    // The debug lines aside.
    let with_err: String = without_own_notes(&with.stderr)
        .lines()
        .filter(|l| !l.starts_with("check cache: "))
        .map(|l| format!("{l}\n"))
        .collect();
    let with_shown = format!(
        "status {:?}\nstdout:\n{}\nstderr:\n{}",
        with.status.code(),
        String::from_utf8_lossy(&with.stdout),
        with_err
    );
    assert!(
        with_shown == shown(&without),
        "{} ({what}): skipping {left_out:?} printed something else: {}\n{with_shown}",
        project.display(),
        first_difference(&shown(&without), &with_shown)
    );
    left_out
}

/// Every example project (a sample outside the slow tier), warm: the
/// plain `check` that leaves out what it can prints what loading
/// everything prints.
#[test]
fn plain_check_skipping_unneeded_namespaces_is_the_same_for_the_example_projects() {
    let projects = example_projects();
    par_map(1024 * 1024, &projects, |project| {
        let skipping = temp_dir("skip-examples-on");
        let loading = temp_dir("skip-examples-off");
        for what in ["cold", "warm"] {
            assert_skipping_unchanged(project, &skipping, &loading, what);
        }
        let _ = std::fs::remove_dir_all(&skipping);
        let _ = std::fs::remove_dir_all(&loading);
    });
}

/// A small project through a series of edits: a plain `check` that leaves
/// out the namespaces nothing re-checked needs prints what loading them
/// all prints, each time, and leaves out what it should. `Base` and
/// `Other` have a warning, kept in their entries; `Mid` has doc links,
/// one into `Leaf`, which can change without `Mid`'s key changing.
#[test]
fn plain_check_skipping_unneeded_namespaces_is_the_same_after_edits() {
    let project = temp_dir("skip-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    let shadow = "import Std (List)\nimport List (map)\n\n\
                  def shadowed: (Nat → Nat) → List Nat → List Nat := map xs => List.map xs map\n";
    let base = format!("namespace Base\n{shadow}\ndef one: Nat := 1\n");
    let mid = "namespace Mid\nimport Base (one)\n\n\
               --| Twice [`one`]; see [`Leaf.thing`].\ndef two: Nat := one + one\n";
    let leaf = "namespace Leaf\nimport Mid (two)\n\ntheorem twoIsTwo: two = 2 := byComputing\n";
    let other = format!("namespace Other\n{shadow}\ndef three: Nat := 3\n");
    let other_tests =
        "namespace Other.Tests\nimport Other (three)\n\ntest \"three\" := three == 3\n";
    write("stitchwort.yaml", "sources: [src]\n");
    write("src/Base.sw", &base);
    write("src/Mid/Mid.sw", mid);
    write("src/Leaf/Leaf.sw", leaf);
    write("src/Other/Other.sw", &other);
    write("src/Other/Tests/Tests.sw", other_tests);
    let skipping = temp_dir("skip-cache-on");
    let loading = temp_dir("skip-cache-off");
    let check = |what: &str| assert_skipping_unchanged(&project, &skipping, &loading, what);
    let names = |ns: &[&str]| ns.iter().map(|n| n.to_string()).collect::<Vec<_>>();

    assert_eq!(check("cold"), names(&[]));
    // Warm: all but `Mid`, whose link to `Leaf.thing` names nothing yet,
    // and `Base` (which it uses).
    assert_eq!(check("warm"), names(&["Leaf", "Other", "Other.Tests"]));
    write("src/Leaf/Leaf.sw", &format!("{leaf}-- touched\n"));
    assert_eq!(check("a leaf edited"), names(&["Other", "Other.Tests"]));
    // `Mid`'s link to `Leaf.thing` resolves now, though its key is the same.
    write(
        "src/Leaf/Leaf.sw",
        &format!("{leaf}\ndef thing: Nat := 4\n"),
    );
    assert_eq!(
        check("a linked name added"),
        names(&["Other", "Other.Tests"])
    );
    write("src/Base.sw", &format!("{base}-- touched\n"));
    assert_eq!(check("the base edited"), names(&["Other", "Other.Tests"]));
    write(
        "src/Other/Other.sw",
        &format!("{other}\ndef bad: Nat := thing\n"),
    );
    // `Leaf` comes before `Other`, whose error's notes may name any
    // namespace checked before it, so everything is loaded.
    assert_eq!(check("an error"), names(&[]));
    write("src/Other/Other.sw", &other);
    write(
        "src/Mid/Mid.sw",
        &format!("{mid}\ntheorem open: one = 1 := ?\n"),
    );
    assert_eq!(check("a goal"), names(&["Other", "Other.Tests"]));
    write("src/Mid/Mid.sw", mid);
    write("src/Other/Other.sw", &format!("{other}\ndef := \n"));
    // `Leaf`'s entry is for the `Mid` with a goal: the cache keeps one
    // entry per namespace.
    assert_eq!(check("a syntax error"), names(&[]));
    write("src/Other/Other.sw", &other);
    // `Mid`'s links resolve, so it is reported from its entry too.
    assert_eq!(
        check("fixed"),
        names(&["Base", "Leaf", "Mid", "Other", "Other.Tests"])
    );
    // A removed namespace re-checks only what asked about the namespace
    // list (SW-6330); nothing here did.
    std::fs::remove_file(project.join("src/Other/Tests/Tests.sw")).unwrap();
    assert_eq!(
        check("a file deleted"),
        names(&["Base", "Leaf", "Mid", "Other"])
    );
    assert_eq!(
        check("warm again"),
        names(&["Base", "Leaf", "Mid", "Other"])
    );
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&skipping);
    let _ = std::fs::remove_dir_all(&loading);
}

/// Doc links are worked out without loading the namespace when each one
/// surely names one thing (SW-4827): a namespace whose links all resolve
/// is reported from its entry; one with a link that may warn is loaded,
/// and so is what it uses. Either way the output is what loading
/// everything prints. `Far.thing` comes and goes with edits to `Far`,
/// which `Flip` doesn't use, so `Flip`'s key never changes.
#[test]
fn plain_check_works_out_doc_links_without_loading() {
    let project = temp_dir("skip-links-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    let lib = "namespace Lib\n\ntype Pt = { x: Nat, y: Nat }\n\n\
               type Shape = | Dot | Line (n: Nat)\n\ndef size: Nat := 3\n";
    // Links through an import, by full names, to the library, to a field
    // and a constructor of another namespace's types, to a function on its
    // own type and one it adds to another namespace's, and to a type that
    // has a constructor of its own name.
    let good = "namespace Good\nimport Lib (size, Pt)\n\n\
                type Twin = | Twin (n: Nat)\n\n\
                def Twin.double (t: Twin): Nat := 2\n\n\
                def Pt.norm (p: Pt): Nat := p.x\n\n\
                --| [`size`], [`Lib.size`], [`List.map`], [`Std.List.length`], \
                [`Pt.x`], [`Lib.Shape.Line`], [`Twin.double`], [`Pt.norm`], \
                [`Twin.Twin`] and [`Twin`].\n\
                def twice: Nat := size + size\n";
    let bad = "namespace Bad\nimport Lib (size)\n\n--| See [`sise`].\ndef four: Nat := size + 1\n";
    // Two of its types have a constructor `Same`.
    let ambiguous = "namespace Amb\n\ntype A = | Same\n\ntype B = | Same | Other\n\n\
                     --| See [`Same`].\ndef five: Nat := 5\n";
    let far = "namespace Far\n\ndef other: Nat := 0\n";
    let flip = "namespace Flip\n\n--| See [`Far.thing`].\ndef six: Nat := 6\n";
    write("stitchwort.yaml", "sources: [src]\n");
    write("src/Lib/Lib.sw", lib);
    write("src/Good/Good.sw", good);
    write("src/Bad/Bad.sw", bad);
    write("src/Amb/Amb.sw", ambiguous);
    write("src/Far/Far.sw", far);
    write("src/Flip/Flip.sw", flip);
    let skipping = temp_dir("skip-links-on");
    let loading = temp_dir("skip-links-off");
    let check = |what: &str| assert_skipping_unchanged(&project, &skipping, &loading, what);
    let names = |ns: &[&str]| ns.iter().map(|n| n.to_string()).collect::<Vec<_>>();

    assert_eq!(check("cold"), names(&[]));
    // `Bad` and `Amb` warn, so they are loaded, and `Lib` with `Bad`; `Flip`
    // warns until `Far` has `thing`.
    assert_eq!(check("warm"), names(&["Far", "Good"]));
    write("src/Far/Far.sw", &format!("{far}\ndef thing: Nat := 4\n"));
    assert_eq!(check("a linked name added"), names(&["Flip", "Good"]));
    assert_eq!(check("warm again"), names(&["Far", "Flip", "Good"]));
    write("src/Far/Far.sw", far);
    // `Far`'s text is back to one the cache still holds (SW-6404).
    assert_eq!(check("a linked name removed"), names(&["Far", "Good"]));
    assert_eq!(check("warm once more"), names(&["Far", "Good"]));
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&skipping);
    let _ = std::fs::remove_dir_all(&loading);
}

/// What a doc link names, and the name a broken one suggests, don't depend
/// on which other namespaces a check loads, nor on the order it checks them
/// in (SW-4827, SW-4836): a namespace it doesn't use counts by what its
/// files declare. `Aa` is checked before `Alpha` and `Zed` after it; with
/// skipping on, `Alpha` isn't loaded at all.
#[test]
fn doc_links_dont_depend_on_what_a_check_loads() {
    let project = temp_dir("links-loaded-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    let deep = "\n\n--| See [`Alpha.T.Mk`], [`Alpha.R.fld`] and [`Alpha.T`].\ndef d: Nat := 1\n";
    write("stitchwort.yaml", "sources: [src]\n");
    write(
        "src/Alpha/Alpha.sw",
        "namespace Alpha\n\ntype T = | Mk\n\ntype R = { fld: Nat }\n\ndef thingy: Nat := 4\n",
    );
    write("src/Aa/Aa.sw", &format!("namespace Aa{deep}"));
    write("src/Zed/Zed.sw", &format!("namespace Zed{deep}"));
    // Each suggests `Alpha.thingy`, whether or not `Alpha` is loaded.
    write(
        "src/Typo/Typo.sw",
        "namespace Typo\n\n--| See [`Alpha.thingx`] and [`Alphb.thingy`].\ndef t: Nat := 1\n",
    );
    // Library constructors by their short names; `Hidden`'s own `Option`
    // hides the library's, so its `Some` names nothing.
    write(
        "src/Ctors/Ctors.sw",
        "namespace Ctors\n\n--| [`Some`], [`None`], [`True`], [`Cons`] and [`Less`].\ndef c: Nat := 1\n",
    );
    write(
        "src/Hidden/Hidden.sw",
        "namespace Hidden\n\ntype Option = | Nope\n\n--| See [`Some`].\ndef h: Nat := 1\n",
    );
    let skipping = temp_dir("links-loaded-on");
    let loading = temp_dir("links-loaded-off");
    let check = |what: &str| assert_skipping_unchanged(&project, &skipping, &loading, what);
    let names = |ns: &[&str]| ns.iter().map(|n| n.to_string()).collect::<Vec<_>>();

    assert_eq!(check("cold"), names(&[]));
    let cold = shown(&plain_check(
        &project,
        &temp_dir("links-loaded-cold"),
        false,
        false,
    ));
    assert!(
        !cold.contains("Aa.sw") && !cold.contains("Zed.sw"),
        "{cold}"
    );
    assert_eq!(
        cold.matches("did you mean `Alpha.thingy`?").count(),
        2,
        "{cold}"
    );
    assert_eq!(check("warm"), names(&["Aa", "Alpha", "Ctors", "Zed"]));
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&skipping);
    let _ = std::fs::remove_dir_all(&loading);
}

/// Links into a namespace that isn't used, to what its declarations make
/// beyond their own names: the members of a type with a dotted name, an
/// equation lemma, a `decreasing` definition's `unfold`. All resolve, with
/// skipping on or off, cold or warm. The namespace whose lemmas a link
/// names is loaded whenever the linking one is (`Zed`), since a lemma
/// counts by what is loaded; `Aa`, with no such link, is checked before
/// `Alpha` and left out with it.
#[test]
fn doc_links_reach_what_declarations_make() {
    let project = temp_dir("links-made-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    write(
        "src/Alpha/Alpha.sw",
        "namespace Alpha\n\ntype Pt = { x: Nat, y: Nat }\n\ntype Pt.Kind = | Big | Small\n\n\
         type Hidden.Cell = { value: Nat }\n\n\
         def kind: Nat -> Nat\n  | 3 => 1\n  | n => 0\n\n\
         def Pt.walk (k n: Nat): Nat\n    decreasing n - k\n:=\n  \
         if k < n then 1 + Pt.walk (k + 1) n [decreasing := lemma k n] else 0\n\n\
         theorem lemma ∀ (k n: Nat) [auto h: k < n]: n - (k + 1) < n - k := arithmetic\n",
    );
    let members = "[`Alpha.Pt.Kind.Big`], [`Alpha.Hidden.Cell.value`], \
                   [`Alpha.Pt.walk.unfold`], [`Alpha.Pt.walk`] and [`Alpha.Pt.Kind`]";
    write(
        "src/Aa/Aa.sw",
        &format!("namespace Aa\n\n--| See {members}.\ndef a: Nat := 1\n"),
    );
    write(
        "src/Zed/Zed.sw",
        &format!(
            "namespace Zed\n\n--| See [`Alpha.kind.eq1`], [`Alpha.kind.eq2`], {members}.\n\
             def z: Nat := 1\n"
        ),
    );
    let skipping = temp_dir("links-made-on");
    let loading = temp_dir("links-made-off");
    let check = |what: &str| assert_skipping_unchanged(&project, &skipping, &loading, what);
    let names = |ns: &[&str]| ns.iter().map(|n| n.to_string()).collect::<Vec<_>>();

    assert_eq!(check("cold"), names(&[]));
    let cold = shown(&plain_check(
        &project,
        &temp_dir("links-made-cold"),
        false,
        false,
    ));
    assert!(!cold.contains("W-DOC-LINK"), "{cold}");
    assert_eq!(check("warm"), names(&["Aa"]));
    let warm = shown(&plain_check(&project, &loading, false, false));
    assert!(!warm.contains("W-DOC-LINK"), "{warm}");
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&skipping);
    let _ = std::fs::remove_dir_all(&loading);
}

/// A doc link means what the file's imports make it mean, cold or warm,
/// skipping or not (SW-4835): two imports of a name make a short link to it
/// ambiguous, and an alias an import gives resolves a link. A replayed
/// namespace has its imports applied again for its links.
#[test]
fn doc_links_through_imports_are_the_same_cold_and_warm() {
    let project = temp_dir("links-imports-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    write("src/A/A.sw", "namespace A\n\ndef x: Nat := 1\n");
    write("src/B/B.sw", "namespace B\n\ndef x: Nat := 2\n");
    write(
        "src/Both/Both.sw",
        "namespace Both\nimport A (x)\nimport B (x)\n\n--| See [`x`].\ndef y: Nat := 3\n",
    );
    write(
        "src/Alias/Alias.sw",
        "namespace Alias\nimport A (x as ex)\n\n--| See [`ex`].\ndef z: Nat := 4\n",
    );
    let skipping = temp_dir("links-imports-on");
    let loading = temp_dir("links-imports-off");
    let check = |what: &str| assert_skipping_unchanged(&project, &skipping, &loading, what);
    let ambiguous = |cache: &Path, skip: bool| {
        let out = shown(&plain_check(&project, cache, skip, false));
        assert!(
            out.contains("the doc link `x` is ambiguous"),
            "skip {skip}: {out}"
        );
        assert!(!out.contains("`ex`"), "skip {skip}: {out}");
    };
    check("cold");
    ambiguous(&temp_dir("links-imports-cold"), false);
    check("warm");
    ambiguous(&skipping, true);
    ambiguous(&loading, false);
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&skipping);
    let _ = std::fs::remove_dir_all(&loading);
}

/// A namespace entry that can't be read is a miss when the plain `check`
/// plans what to load: the namespace is checked again, not left out, and
/// so is what uses it; what is printed is what loading everything prints.
/// The cache holds the elaborator's candidates for `L-FORALL-ARROW`, which
/// only the file's text can confirm; a namespace reported from its entry
/// without loading it must still be filtered by that text (SW-3637), as one
/// that is loaded is.
#[test]
fn plain_check_reports_no_arrow_forall_for_a_header_parameter_from_an_entry() {
    let project = temp_dir("skip-arrow-project");
    std::fs::write(project.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::create_dir_all(project.join("src")).unwrap();
    std::fs::write(
        project.join("src/Lib.sw"),
        "namespace Lib\n\ntheorem same (n: Nat): n = n := byComputing\n",
    )
    .unwrap();
    let skipping = temp_dir("skip-arrow-on");
    let loading = temp_dir("skip-arrow-off");
    for what in ["cold", "warm"] {
        let left_out = assert_skipping_unchanged(&project, &skipping, &loading, what);
        if what == "warm" {
            assert_eq!(left_out, ["Lib"], "the warm run reports Lib from its entry");
        }
    }
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&skipping);
    let _ = std::fs::remove_dir_all(&loading);
}

#[test]
fn plain_check_checks_a_namespace_whose_entry_is_corrupt() {
    let project = temp_dir("skip-corrupt-project");
    let write = |path: &str, text: &str| {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    write(
        "src/Lib.sw",
        "namespace Lib\n\ndef double (n: Nat): Nat := n + n\n",
    );
    write(
        "src/App.sw",
        "namespace App\nimport Lib (double)\n\ntheorem four: double 2 = 4 := byComputing\n",
    );
    write("src/Solo.sw", "namespace Solo\n\ndef five: Nat := 5\n");
    let skipping = temp_dir("skip-corrupt-on");
    let loading = temp_dir("skip-corrupt-off");
    let check = |what: &str| assert_skipping_unchanged(&project, &skipping, &loading, what);
    let names = |ns: &[&str]| ns.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    check("cold");
    assert_eq!(check("warm"), names(&["App", "Lib", "Solo"]));
    let entry = |ns: &str| -> PathBuf {
        let found: Vec<PathBuf> = std::fs::read_dir(skipping.join("check"))
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .filter(|p| (p.file_name().unwrap().to_string_lossy()).contains(&format!("-ns.{ns}-")))
            .collect();
        assert_eq!(found.len(), 1, "{found:?}");
        found[0].clone()
    };
    // A byte flipped in the middle of `Solo`'s entry (each run rewrites it).
    let flip = |path: &Path| {
        let mut bytes = std::fs::read(path).unwrap();
        let middle = bytes.len() / 2;
        bytes[middle] ^= 0xff;
        std::fs::write(path, &bytes).unwrap();
    };
    flip(&entry("Solo"));
    assert_eq!(check("Solo's entry corrupt"), names(&["App", "Lib"]));
    // Cut short.
    let lib = entry("Lib");
    let bytes = std::fs::read(&lib).unwrap();
    std::fs::write(&lib, &bytes[..bytes.len() / 3]).unwrap();
    assert_eq!(check("Lib's entry cut short"), names(&["Solo"]));
    // Gone.
    std::fs::remove_file(entry("App")).unwrap();
    assert_eq!(check("App's entry gone"), names(&["Solo"]));
    assert_eq!(check("warm again"), names(&["App", "Lib", "Solo"]));
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&skipping);
    let _ = std::fs::remove_dir_all(&loading);
}

// ---- Edits to the standard library (SW-1330) ----------------------------

/// Copies the directory `from` to `to`.
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap().flatten() {
        let target = to.join(entry.file_name());
        if entry.path().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// A plain `check` of `project` reading the library from `std_dir`, with a
/// cache in `cache` or without (`--no-cache`): what it printed, the debug
/// lines aside; the namespaces it elaborated because their entries
/// didn't fit; and every namespace it elaborated, whether or not an entry
/// had its key.
fn check_with_std(
    project: &Path,
    std_dir: &Path,
    cache: Option<&Path>,
) -> (String, Vec<String>, Vec<String>) {
    let mut args = vec!["check", "--project", project.to_str().unwrap()];
    match cache {
        Some(dir) => args.extend(["--cache-dir", dir.to_str().unwrap()]),
        None => args.push("--no-cache"),
    }
    let output = stitchwort(
        &args,
        &[
            ("STITCHWORT_STD_DIR", std_dir.to_str().unwrap()),
            ("STITCHWORT_CACHE_DEBUG", "1"),
        ],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    let mut missed: Vec<String> = stderr
        .lines()
        .filter_map(|l| {
            let (name, _) = l.strip_prefix("check cache: ")?.split_once(": a miss")?;
            // A key no longer holds the library's names (the entry's stamp
            // does, SW-4409), so an edit shows as a miss on the entry the
            // key finds, named by its unit: `ns.X` for a namespace, `std.X`
            // for a library file, `the core` for the core (SW-4814): not
            // namespaces, so not counted.
            match name.strip_prefix("ns.") {
                Some(ns) => Some(ns.to_string()),
                None => (!name.starts_with("std.") && name != "the core").then(|| name.to_string()),
            }
        })
        .collect();
    missed.sort();
    missed.dedup();
    let elaborated: Vec<String> = stderr
        .lines()
        .filter_map(|l| {
            let ns = l
                .strip_prefix("check cache: ")?
                .strip_suffix(": elaborated")?;
            Some(ns.to_string())
        })
        .collect();
    let printed = format!(
        "status {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        without_own_notes(&output.stderr)
            .lines()
            .filter(|l| !l.starts_with("check cache: "))
            .map(|l| format!("{l}\n"))
            .collect::<String>()
    );
    (printed, missed, elaborated)
}

/// A project with `files`, a copy of the library to edit, and an empty cache.
fn std_edit_fixture(name: &str, files: &[(&str, &str)]) -> (PathBuf, PathBuf, PathBuf) {
    let project = temp_dir(name);
    std::fs::write(project.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::create_dir_all(project.join("src")).unwrap();
    for (path, text) in files {
        std::fs::write(project.join(path), text).unwrap();
    }
    let std_dir = temp_dir(&format!("{name}-std"));
    copy_dir(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std_dir,
    );
    (project, std_dir, temp_dir(&format!("{name}-cache")))
}

/// A `check` of `project` from `cache` prints what a fresh one does, and
/// elaborates `expect` again. A namespace is elaborated again if its entry
/// didn't fit (a miss), or its key changed so that there was none to try
/// (seen from the entry it writes, or, if it writes none, from its debug
/// line).
fn check_step(
    (project, std_dir, cache): (&Path, &Path, &Path),
    what: &str,
    expect: &[&str],
) -> String {
    let (fresh, ..) = check_with_std(project, std_dir, None);
    let before = if cache.join("check").exists() {
        namespace_entry_keys(cache)
    } else {
        Default::default()
    };
    let (cached, mut missed, elaborated) = check_with_std(project, std_dir, Some(cache));
    // One whose key is new finds no entry, so neither misses nor (if it
    // writes none, as beside a dependency with an error) changes its key.
    missed.extend(elaborated.into_iter().filter(|ns| before.contains_key(ns)));
    for (unit, key) in namespace_entry_keys(cache) {
        if before.get(&unit).is_some_and(|old| *old != key) {
            missed.push(unit);
        }
    }
    missed.sort();
    missed.dedup();
    assert!(
        cached == fresh,
        "{what}: the cache changed what `check` prints: {}",
        first_difference(&fresh, &cached)
    );
    assert_eq!(missed, expect, "{what}: namespaces elaborated again");
    fresh
}

/// Replaces the first `from` in the library file `file` of `std_dir`.
fn edit_std(std_dir: &Path, file: &str, from: &str, to: &str) {
    let path = std_dir.join(file);
    let old = std::fs::read_to_string(&path).unwrap();
    assert!(old.contains(from), "{file} has no `{from}`");
    std::fs::write(path, old.replacen(from, to, 1)).unwrap();
}

/// `B` never names `Option`'s lemma file, but its `rewrite` needs
/// `Option.mapCong`, which lives in the file of `Option.map`; `A` loads the
/// lemma file too. An edit to `Option.mapCong` must reach `B`'s entry
/// (SW-1354 makes a result independent of what else the run loads, so the
/// entry's list of the files it needs is enough).
#[test]
fn an_entry_is_a_miss_when_a_library_file_loaded_beside_it_changed() {
    let (project, std_dir, cache) = std_edit_fixture(
        "std-lookup",
        &[
            (
                "src/A.sw",
                "namespace A\nimport Std (Option)\n\n\
                 theorem idem (x: Option Nat): Option.map x (y => y) = x := Option.mapId x\n",
            ),
            (
                "src/B.sw",
                "namespace B\nimport Std (Option)\n\ndef inc (x: Nat): Nat := Succ x\n\n\
                 theorem incIs (x: Nat): inc x = Succ x := byComputing\n\n\
                 theorem t (o: Option Nat): Option.map o (x => inc x) = Option.map o (x => Succ x) := \
                 rewrite incIs\n",
            ),
        ],
    );
    let dirs = (&*project, &*std_dir, &*cache);
    check_step(dirs, "cold", &[]);
    check_step(dirs, "warm", &[]);
    edit_std(
        &std_dir,
        "Option/Option.sw",
        "Option.map x f1 = Option.map x f2 :=\n  match x with\n    | None => byComputing\n    | Some y => Eq.cong Some (ef y)",
        "Option.map x f1 = Option.map x f1 :=\n  match x with\n    | None => byComputing\n    | Some y => byComputing",
    );
    let after = check_step(dirs, "a lemma found by lookup changed", &["A", "B"]);
    assert!(after.contains("E-REWRITE-CONG"), "{after}");
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&std_dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A test that may give up is checked through `Std.Fail.testOutcome`, whose
/// file no source names (SW-7006). A warm run never replays the namespace
/// without that file loaded, and an edit to
/// `testOutcome` reaches it (SW-7010). Every program test needs that file
/// before its namespace is elaborated, so the namespace is recorded, and a
/// warm run replays it (SW-7017).
#[test]
fn a_test_checked_through_test_outcome_is_replayed_until_it_changes() {
    let (project, std_dir, cache) = std_edit_fixture(
        "test-outcome",
        &[
            (
                "src/A.sw",
                "namespace A\nimport Std (Abort)\n\n\
                 def mayStop (n: Nat): {Abort} Bool := n == 1\n\n\
                 test \"may give up, doesn't\" := mayStop 1\n",
            ),
            ("src/B.sw", "namespace B\n\ndef three: Nat := 3\n"),
        ],
    );
    let run = |what: &str| {
        let (fresh, ..) = check_with_std(&project, &std_dir, None);
        let (cached, _, elaborated) = check_with_std(&project, &std_dir, Some(&cache));
        assert!(
            cached == fresh,
            "{what}: the cache changed what `check` prints: {}",
            first_difference(&fresh, &cached)
        );
        (fresh, elaborated)
    };
    let (cold, _) = run("cold");
    assert!(cold.starts_with("status Some(0)"), "{cold}");
    let (warm, elaborated) = run("warm");
    assert!(warm.starts_with("status Some(0)"), "{warm}");
    assert!(
        !elaborated.iter().any(|ns| ns == "A"),
        "A is elaborated again though nothing changed: {elaborated:?}"
    );
    edit_std(
        &std_dir,
        "Fail/Fail.sw",
        "def Fail.testOutcome (body: () → {Abort, Fail | e} a): {e} Result a Text := Fail.toResult (() =>",
        "def Fail.testOutcome (body: () → {Abort, Fail | e} a): {e} Result a Text := Fail.toResult (() => Nat.zero +",
    );
    let (edited, elaborated) = run("testOutcome edited");
    assert!(!edited.starts_with("status Some(0)"), "{edited}");
    assert!(
        elaborated.iter().any(|ns| ns == "A"),
        "A not checked again after `testOutcome` changed: {elaborated:?}"
    );
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&std_dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// An edit to the library's text reaches exactly the namespaces whose
/// results it can change, and the cache never hides what a fresh check
/// reports (the check cache's key holds no copy of the library's text; it
/// holds the core, the library's names, and the text of the files a
/// namespace loads).
#[test]
fn a_library_edit_re_checks_what_it_can_change_and_nothing_else() {
    let files: &[(&str, &str)] = &[
        ("src/Plain.sw", "namespace Plain\n\ndef three: Nat := 3\n"),
        (
            "src/Fancy.sw",
            "namespace Fancy\nimport Std (Ansi)\n\ndef hi: Text := Ansi.bold \"hi\"\n\n\
                 theorem hi_is: hi = \"\\u{1b}[1mhi\\u{1b}[22m\" := byComputing\n",
        ),
        (
            "src/Sum.sw",
            "namespace Sum\n\ndef six: Nat := [1, 2, 3].sumBy (x => x)\n\n\
                 theorem six_is_six: six = 6 := byComputing\n",
        ),
        // Uses no library file itself, but depends on `Wild.hi`, whose hash
        // the `Ansi` edit changes, so its entry misses through that
        // dependency.
        (
            "src/Dep.sw",
            "namespace Dep\nimport Wild (hi)\n\ndef again: Text := hi\n",
        ),
        // Both files declare `bold`, but only `Ansi`'s is used.
        (
            "src/Wild.sw",
            "namespace Wild\nimport Std.Ansi (..)\nimport Std.Key (..)\n\n\
                 def hi: Text := bold \"hi\"\n",
        ),
    ];
    let (project, std_dir, cache) = std_edit_fixture("std-edit", files);
    let dirs = (&*project, &*std_dir, &*cache);
    let check = |what: &str, expect: &[&str]| check_step(dirs, what, expect);
    let append = |file: &str, text: &str| {
        let path = std_dir.join(file);
        let old = std::fs::read_to_string(&path).unwrap();
        std::fs::write(path, old + text).unwrap();
    };
    let replace = |file: &str, from: &str, to: &str| edit_std(&std_dir, file, from, to);

    let first = check("cold", &[]);
    assert!(first.contains("status Some(0)"), "{first}");
    assert_eq!(namespace_entries(&cache), 5);
    check("warm", &[]);

    // A comment in a file no namespace loads: its text isn't in their keys.
    append("Graph/Search.sw", "\n-- a comment\n");
    check("a comment in a file nothing loads", &[]);

    // A body that `Fancy` and `Wild` use (through `Ansi`) changes, and so
    // does `Dep`, which depends on `Wild`; `Plain` and `Sum` load nothing
    // that reaches it. `Fancy`'s theorem now fails.
    replace("Terminal/Ansi.sw", "\\u{1b}[1m${text}", "\\u{1b}[2m${text}");
    let after = check(
        "a used definition's body changed",
        &["Dep", "Fancy", "Wild"],
    );
    assert!(after.contains("E-REFL"), "{after}");

    // A name nothing uses is added, to a file nothing loads: a name can make
    // a short name ambiguous in a namespace that never writes it (`Wild`'s
    // `bold`), so every namespace is checked again. (`Fancy` and `Wild` have
    // errors, so write no entries; the ones they left are stale and miss.
    // `Wild`'s error leaves it no digest, so `Dep`'s key is new: no entry
    // is found to miss, and none is written beside the error, but it is
    // elaborated.)
    append("Terminal/Key.sw", "\ndef Key.bold: Nat := 1\n");
    let after = check("a name added", &["Dep", "Fancy", "Plain", "Sum", "Wild"]);
    assert!(after.contains("E-AMBIGUOUS"), "{after}");
    assert!(after.contains("E-REFL"), "{after}");

    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&std_dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A namespace's result doesn't depend on which library files the other
/// namespaces of the run load (SW-1354). `B` rewrites inside `Option.map`,
/// which needs `Option.mapCong`; `A` loads `Option/Lemmas.sw` (for
/// `Option.mapId`) and `B` doesn't. `B` checks the same alone, beside an
/// `A` that loads that file and beside one that doesn't: fresh, with a cold
/// cache and with a warm one.
#[test]
fn a_namespace_checks_the_same_whatever_else_the_run_loads() {
    let b = "namespace B\nimport Std (Option)\n\ndef inc (x: Nat): Nat := Succ x\n\n\
             theorem incIs (x: Nat): inc x = Succ x := byComputing\n\n\
             theorem t (o: Option Nat): Option.map o (x => inc x) = Option.map o (x => Succ x) := \
             rewrite incIs\n";
    let lemmas = "namespace A\nimport Std (Option)\n\n\
                  theorem idem (x: Option Nat): Option.map x (y => y) = x := Option.mapId x\n";
    let plain = "namespace A\n\ndef one: Nat := 1\n";
    for (what, a) in [
        ("alone", None),
        ("with A", Some(lemmas)),
        ("with a plain A", Some(plain)),
    ] {
        let project = temp_dir("loads-project");
        std::fs::create_dir_all(project.join("src")).unwrap();
        std::fs::write(project.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
        std::fs::write(project.join("src/B.sw"), b).unwrap();
        if let Some(a) = a {
            std::fs::write(project.join("src/A.sw"), a).unwrap();
        }
        let namespaces = if a.is_some() { 2 } else { 1 };
        let cache = temp_dir("loads-cache");
        let dir = project.to_str().unwrap();
        let fresh = stitchwort(&["check", "--project", dir, "--no-cache"], &[]);
        let runs = [
            ("fresh", fresh),
            ("cold", plain_check(&project, &cache, true, false)),
            ("warm", plain_check(&project, &cache, true, false)),
        ];
        for (when, output) in &runs {
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                output.status.success()
                    && stderr.contains(&format!("checked {namespaces} namespace")),
                "{what}, {when}: {}",
                shown(output)
            );
        }
        let _ = std::fs::remove_dir_all(&project);
        let _ = std::fs::remove_dir_all(&cache);
    }
}

/// `check --std` loads the library file it names and checks its bodies,
/// even from a warm cache, and a program that never names the file doesn't
/// see the edit (SW-2863: the lazy library only checks what is needed).
#[test]
fn check_std_checks_the_named_library_file_in_full() {
    let (project, std_dir, cache) = std_edit_fixture("check-std", &[]);
    let std_arg = std_dir.to_str().unwrap();
    let cache_arg = cache.to_str().unwrap();
    let check_std = |target: &str| {
        let output = stitchwort(
            &[
                "--std-dir",
                std_arg,
                "check",
                "--cache-dir",
                cache_arg,
                "--std",
                target,
            ],
            &[],
        );
        (
            output.status.code(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    for target in ["Option/Option.sw", "Std.Option.Option", "Option"] {
        let (status, stderr) = check_std(target);
        assert_eq!(status, Some(0), "{target}: {stderr}");
    }
    edit_std(
        &std_dir,
        "Option/Option.sw",
        "Option.map x f1 = Option.map x f2 :=\n  match x with\n    | None => byComputing\n    | Some y => Eq.cong Some (ef y)",
        "Option.map x f1 = Option.map x f2 :=\n  match x with\n    | None => byComputing\n    | Some y => byComputing",
    );
    let (status, stderr) = check_std("Std.Option.Option");
    assert_eq!(status, Some(1), "{stderr}");
    assert!(
        stderr.contains("the library file `std/Option/Option.sw` doesn't check"),
        "{stderr}"
    );
    // A program that doesn't use the file, with the same library, is fine.
    let program = project.join("a.sw");
    std::fs::write(&program, "def x: Nat := 1\n").unwrap();
    let output = stitchwort(
        &[
            "--std-dir",
            std_arg,
            "check",
            "--no-cache",
            program.to_str().unwrap(),
        ],
        &[],
    );
    assert!(output.status.success(), "{}", shown(&output));
    let (status, stderr) = check_std("Nope");
    assert_eq!(status, Some(1), "{stderr}");
    assert!(stderr.contains("E-STD-TARGET"), "{stderr}");
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&std_dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A panic while checking a namespace, in a worker or in the check after
/// the fill, ends `check` with an `E-INTERNAL` error naming the namespace
/// and giving the panic's message, and the exit status of any other failed
/// check, not the 101 of an uncaught panic (SW-4918). The variable is read
/// only in dev and test builds (`test-bypass`).
#[test]
fn a_panic_while_checking_is_reported_as_an_internal_error_naming_the_namespace() {
    let project = temp_dir("panic-internal");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/A.sw", "namespace A\n\ndef one: Nat := 1\n"),
        ("src/B.sw", "namespace B\n\ndef two: Nat := 2\n"),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    for jobs in ["1", "2"] {
        let cache = temp_dir("panic-internal-cache");
        let output = stitchwort(
            &[
                "check",
                "--project",
                project.to_str().unwrap(),
                "--cache-dir",
                cache.to_str().unwrap(),
            ],
            &[("STITCHWORT_JOBS", jobs), ("STITCHWORT_TEST_PANIC_IN", "B")],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(1),
            "jobs {jobs}: {}",
            shown(&output)
        );
        assert!(
            stderr.contains("E-INTERNAL")
                && stderr.contains("namespace `B`")
                && stderr.contains("test panic while checking `B`"),
            "jobs {jobs}: {}",
            shown(&output)
        );
        let _ = std::fs::remove_dir_all(&cache);
    }
    let _ = std::fs::remove_dir_all(&project);
}

/// A trial of a hint's rewritten form that runs out of steps means no hint,
/// and doesn't fail a declaration that checks (SW-6989). The step limit of
/// the trial is cut to 1 in test builds.
#[test]
fn a_hint_trial_that_runs_out_gives_no_hint_and_no_error() {
    let dir = temp_dir("hint-trial");
    let file = dir.join("trial.sw");
    std::fs::write(
        &file,
        "import Std (Fail, List, Option)\n\
         \n\
         type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }\n\
         \n\
         def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=\n  \
           { items = xs, first = first, isHead = isHead }\n\
         \n\
         def viaNone (xs: List Nat): {Fail} Headed := match h: xs.head with\n  \
           | None => Fail.fail \"empty\"\n  \
           | Some first => headed xs first\n",
    )
    .unwrap();
    let path = file.to_str().unwrap();
    let hinted = stitchwort(&["lint", path], &[]);
    assert!(
        String::from_utf8_lossy(&hinted.stdout).contains("L-MATCH-OR-FAIL")
            || String::from_utf8_lossy(&hinted.stderr).contains("L-MATCH-OR-FAIL"),
        "{}",
        shown(&hinted)
    );
    let cut = stitchwort(&["lint", path], &[("STITCHWORT_TEST_TRIAL_WORK", "1")]);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&cut.stdout),
        String::from_utf8_lossy(&cut.stderr)
    );
    assert!(
        cut.status.success() && !text.contains("L-MATCH-OR-FAIL") && !text.contains("Error"),
        "{}",
        shown(&cut)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Finding out whether code earns a hint has steps of its own: where they run
/// out there is no hint, and the code checks as it did (SW-8891). They are cut
/// to 1 in test builds. Without the cut each of these has its hint.
#[test]
fn a_hint_that_runs_out_of_its_steps_is_left_out() {
    let dir = temp_dir("hint-steps");
    let file = dir.join("hints.sw");
    std::fs::write(
        &file,
        "import Std (List, Nat, Parse)\n\
         import Std.Parse (natDigits)\n\
         \n\
         def twice (n: Nat): Nat := n * 2\n\
         \n\
         def next (n: Nat): Nat := n + 1\n\
         \n\
         def both (xs: List Nat): List Nat := xs.map (x => twice (next x))\n\
         \n\
         def short (xs: List Nat): {Parse Char} Nat :=\n  \
           xs.map next\n  \
           natDigits (atLeast := 1) (atMost := 3)\n",
    )
    .unwrap();
    let path = file.to_str().unwrap();
    let hints = |env: &[(&str, &str)]| {
        let output = stitchwort(&["lint", path], env);
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!text.contains("Error"), "{text}");
        ["L-COMPOSE", "W-NO-EFFECT"].map(|code| text.contains(code))
    };
    assert_eq!(hints(&[]), [true, true]);
    assert_eq!(
        hints(&[("STITCHWORT_TEST_HINT_STEPS", "1")]),
        [false, false]
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A panic while checking a declaration names it as well as its namespace
/// (SW-6996).
#[test]
fn a_panic_while_checking_a_declaration_names_the_declaration() {
    let project = temp_dir("panic-internal-decl");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        (
            "src/B.sw",
            "namespace B\n\ndef one: Nat := 1\n\ndef two: Nat := 2\n",
        ),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    for jobs in ["1", "2"] {
        let cache = temp_dir("panic-internal-decl-cache");
        let output = stitchwort(
            &[
                "check",
                "--project",
                project.to_str().unwrap(),
                "--cache-dir",
                cache.to_str().unwrap(),
            ],
            &[
                ("STITCHWORT_JOBS", jobs),
                ("STITCHWORT_TEST_PANIC_IN_DECL", "two"),
            ],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(1),
            "jobs {jobs}: {}",
            shown(&output)
        );
        assert!(
            stderr.contains("while checking `two` in namespace `B`"),
            "jobs {jobs}: {}",
            shown(&output)
        );
        let _ = std::fs::remove_dir_all(&cache);
    }
    let _ = std::fs::remove_dir_all(&project);
}

/// `test`, `run` and `build` check the project too, and a panic in that
/// check ends them as `check`'s does (SW-4979): an `E-INTERNAL` error
/// naming the namespace, and exit status 1, not an uncaught panic's 101.
#[test]
fn a_panic_while_testing_running_or_building_is_reported_as_an_internal_error() {
    let project = temp_dir("panic-internal-other");
    for (path, text) in [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/A.sw", "namespace A\n\ndef main () : {IO} () := ()\n"),
        ("src/B.sw", "namespace B\n\ndef two: Nat := 2\n"),
    ] {
        let full = project.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    let out = project.join("built");
    let (project_arg, out_arg) = (project.to_str().unwrap(), out.to_str().unwrap());
    for args in [
        vec!["test", "--project", project_arg],
        vec!["run", "A.main", "--project", project_arg],
        vec!["build", "A.main", "--project", project_arg, "-o", out_arg],
    ] {
        let cache = temp_dir("panic-internal-other-cache");
        let mut args = args;
        args.extend(["--cache-dir", cache.to_str().unwrap()]);
        let output = stitchwort(&args, &[("STITCHWORT_TEST_PANIC_IN", "A")]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(1),
            "{args:?}: {}",
            shown(&output)
        );
        assert!(
            stderr.contains("E-INTERNAL")
                && stderr.contains("namespace `A`")
                && stderr.contains("test panic while checking `A`"),
            "{args:?}: {}",
            shown(&output)
        );
        let _ = std::fs::remove_dir_all(&cache);
    }
    let _ = std::fs::remove_dir_all(&project);
}
