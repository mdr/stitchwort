//! `STITCHWORT_TIMINGS`: the per-declaration table
//! (crates/elab/src/timings.rs, docs/proposals/proof-check-speed.md).

use std::path::PathBuf;
use std::process::Command;

/// Writes `source` to a temporary file called `name`.
fn source_file(name: &str, source: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("stitchwort-timings-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join(name);
    std::fs::write(&path, source).expect("write source");
    path
}

/// A row of the declaration table: name, elaboration ms, kernel ms, total ms, steps,
/// nodes, largest read-back, most frames.
struct Row {
    name: String,
    ms: f64,
    steps: u64,
    nodes: u64,
    readback: u64,
    frames: u64,
}

/// Checks `path` with `STITCHWORT_TIMINGS=value`; the declaration table's
/// rows, and the line after them.
fn declaration_rows(path: &PathBuf, value: &str) -> (Vec<Row>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache"])
        .arg(path)
        .env("STITCHWORT_TIMINGS", value)
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "check failed:\n{stderr}");
    let mut lines = stderr
        .lines()
        .skip_while(|l| !l.starts_with("declaration "))
        .skip(1);
    let mut rows = Vec::new();
    let mut after = String::new();
    for line in lines.by_ref() {
        // The name may contain spaces (`test "x"`, `a, b`):
        // the seven numbers are the last seven columns.
        let words: Vec<&str> = line.split_whitespace().collect();
        let numbers: Option<Vec<f64>> = words
            .iter()
            .rev()
            .take(7)
            .map(|w| w.parse::<f64>().ok())
            .collect();
        match numbers {
            Some(n) if words.len() > 7 => rows.push(Row {
                name: words[..words.len() - 7].join(" "),
                ms: n[4],
                steps: n[3] as u64,
                nodes: n[2] as u64,
                readback: n[1] as u64,
                frames: n[0] as u64,
            }),
            _ => {
                after = line.to_string();
                break;
            }
        }
    }
    (rows, after)
}

#[test]
fn declarations_are_listed_slowest_first_with_full_names() {
    // `slow` computes a long list while checking; the rest are trivial.
    let mut source = String::from(
        "import Std (List, Nat)\n\n\
         theorem slow: List.length (List.range 0 3000) = 3000 := byComputing\n\n\
         def even: Nat -> Bool\n  | Zero => True\n  | Succ n => odd n\n\n\
         def odd: Nat -> Bool\n  | Zero => False\n  | Succ n => even n\n\n\
         test \"small\" := 1 + 1 == 2\n",
    );
    for i in 0..25 {
        source.push_str(&format!("\ndef small{i}: Nat := {i}\n"));
    }
    let path = source_file("timings.sw", &source);

    // Every declaration checked is listed, the core's and the library's
    // too, slowest first.
    let (all, after) = declaration_rows(&path, "decls");
    assert_eq!(after, "");
    for pair in all.windows(2) {
        // Each time is rounded to 0.1 ms on its own.
        assert!(
            pair[0].ms + 0.11 >= pair[1].ms,
            "{} before {}",
            pair[0].name,
            pair[1].name
        );
    }
    assert!(all.iter().any(|r| r.name == "Std.List.length"));
    // This file's, by the names `check --only` takes; a mutually recursive pair is one row.
    // The equations a definition made are rows of their own
    // (`small0 (equations)`), checked by their own test below.
    let rows: Vec<&Row> = all
        .iter()
        .filter(|r| !r.name.starts_with("Std.") && !r.name.ends_with("(equations)"))
        .collect();
    let names: Vec<&str> = rows.iter().map(|r| r.name.as_str()).collect();
    assert_eq!(rows.len(), 28, "{names:?}");
    assert!(names.contains(&"slow"), "{names:?}");
    assert!(names.contains(&"even, odd"), "{names:?}");
    assert!(names.contains(&"test \"small\""), "{names:?}");
    assert!(names.contains(&"small24"), "{names:?}");
    // The table is sorted by wall-clock time, so under load a descheduled
    // trivial declaration can overtake `slow`; the sortedness loop above
    // checks the order itself. `slow`'s work is deterministic: it took
    // evaluation steps, more than any other row from this file, where a
    // constant made one small term.
    let slow = rows.iter().find(|r| r.name == "slow").expect("slow");
    assert!(slow.steps > 3000, "{}", slow.steps);
    assert!(
        rows.iter().all(|r| r.steps <= slow.steps),
        "{} is not the most steps: {:?}",
        slow.name,
        rows.iter().map(|r| (&r.name, r.steps)).collect::<Vec<_>>()
    );
    let small = rows.iter().find(|r| r.name == "small3").unwrap();
    assert!(small.nodes > 0 && small.nodes < 10, "{}", small.nodes);

    // By default, the 20 slowest, and a count of the rest.
    let (rows, after) = declaration_rows(&path, "1");
    assert_eq!(rows.len(), 20);
    assert_eq!(
        after,
        format!(
            "({} more; --timings=all lists every declaration)",
            all.len() - 20
        )
    );
}

/// A theorem that unfolds an opaque definition reads its body back whole
/// (docs/proposals/term-sharing.md, stage 0c): `replicate k n` is `4k + 5`
/// nodes by `Limits::size`'s count, and `k` frames deep to compute.
#[test]
fn the_largest_read_back_and_deepest_frames_are_reported() {
    let source = |k: usize| {
        format!(
            "import Std (List, Nat, Eq)\n\n\
             def replicate : Nat -> a -> List a\n  | Zero,   x => Nil\n  \
             | Succ n, x => Cons x (replicate n x)\n\n\
             opaque def big (n: Nat): List Nat := replicate {k} n\n\n\
             theorem t (n: Nat): big n = big n unfolding big := \
             rewrite (byComputing: big n = big n)\n"
        )
    };
    let theorem = |k: usize| {
        let path = source_file(&format!("readback{k}.sw"), &source(k));
        let (rows, _) = declaration_rows(&path, "decls");
        let row = rows.into_iter().find(|r| r.name == "t").expect("t");
        (row.readback, row.frames)
    };
    let (small, small_frames) = theorem(50);
    let (large, large_frames) = theorem(100);
    assert_eq!(small, 4 * 50 + 5);
    assert_eq!(large, 4 * 100 + 5);
    assert!(small_frames > 0 && large_frames > 0);
    // Frames follow how deeply a check recurses: checking a list literal
    // holds one per element.
    let list = |n: usize| {
        let items: Vec<String> = (1..=n).map(|i| i.to_string()).collect();
        let list = format!("[{}]", items.join(", "));
        let path = source_file(
            &format!("frames{n}.sw"),
            &format!("import Std (List, Nat)\n\ntheorem l: {list} = {list} := byComputing\n"),
        );
        let (rows, _) = declaration_rows(&path, "decls");
        rows.into_iter().find(|r| r.name == "l").expect("l").frames
    };
    assert_eq!((list(10), list(20)), (10, 20));
    // Declarations that read nothing back say so.
    let path = source_file("readback_none.sw", "def one: Nat := 1\n");
    let (rows, _) = declaration_rows(&path, "decls");
    let one = rows.iter().find(|r| r.name == "one").expect("one");
    assert_eq!(one.readback, 0);
    // The summary table lists the declaration among the largest read-backs;
    // std's own derived instances read back more, so it isn't the largest.
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache"])
        .arg(source_file("readback_summary.sw", &source(50)))
        .env("STITCHWORT_TIMINGS", "decls")
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let row = stderr
        .lines()
        .rfind(|l| l.trim_start().starts_with("t ") && !l.contains("(equations)"))
        .unwrap_or_else(|| panic!("{stderr}"));
    // 3 frames: a call's arguments are evaluated under one frame, not two
    // per argument as nested applications were (SW-6505), where this was 5.
    assert_eq!(
        row.split_whitespace().collect::<Vec<_>>(),
        ["t", "205", "3"]
    );
}

/// `check --timings[=all|N]`: the namespace table, then the declaration
/// table with elaboration, kernel and total times, slowest first. Asserts
/// on the layout, not the numbers.
#[test]
fn check_timings_lists_namespaces_and_declarations() {
    let base = std::env::temp_dir().join(format!("stitchwort-timings-flag-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace A\n\ndef one: Nat := 1\n\ndef two: Nat := 2\n\ndef three: Nat := 3\n",
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("check")
            .args(args)
            .current_dir(&dir)
            .output()
            .expect("run stitchwort");
        assert!(out.status.success(), "{out:?}");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };

    // Cold: the project's own declarations, by full name.
    let stderr = run(&["--no-cache", "--timings=all", "A"]);
    let table: Vec<&str> = stderr
        .lines()
        .skip_while(|l| !l.starts_with("declaration "))
        .collect();
    let header: Vec<&str> = table[0].split_whitespace().collect();
    assert_eq!(
        header[..8],
        [
            "declaration",
            "elab",
            "ms",
            "kernel",
            "ms",
            "total",
            "ms",
            "steps"
        ]
    );
    for name in ["A.one", "A.two", "A.three"] {
        assert!(
            table.iter().any(|l| l.starts_with(&format!("{name} "))),
            "{name} missing:\n{stderr}"
        );
    }
    assert!(stderr.lines().any(|l| l.starts_with("A ")), "{stderr}");
    assert!(stderr.lines().any(|l| l.starts_with("total ")), "{stderr}");

    // A count limits the table and says how many it left out.
    let stderr = run(&["--no-cache", "--timings=2", "A"]);
    assert!(
        stderr.contains("more; --timings=all lists every declaration)"),
        "{stderr}"
    );
    // Without the flag, nothing is printed.
    let stderr = run(&["--no-cache", "A"]);
    assert!(!stderr.contains("declaration "), "{stderr}");

    // Warm: the namespace comes from the cache, and is marked, not timed.
    run(&["A"]);
    let stderr = run(&["--timings", "A"]);
    assert!(stderr.contains("A (cached)"), "{stderr}");
    // Its declarations weren't checked, so they have no rows.
    let stderr = run(&["--timings=all", "A"]);
    assert!(!stderr.contains("A.one"), "{stderr}");
}

/// `check --timings` ends with `components: N elaborated, M from the cache`:
/// the project's components, once per run, whatever the cache answered for.
#[test]
fn check_timings_counts_components_elaborated_and_cached() {
    let base =
        std::env::temp_dir().join(format!("stitchwort-timings-counts-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace A\n\ndef one: Nat := 1\n\ndef two: Nat := 2\n\ndef three: Nat := 3\n",
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("check")
            .args(args)
            .current_dir(&dir)
            .output()
            .expect("run stitchwort");
        assert!(out.status.success(), "{out:?}");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };

    // Cold, and without a cache: every component was elaborated, and no
    // whole namespace came from an entry.
    let stderr = run(&["--no-cache", "--timings", "A"]);
    assert!(
        stderr.contains("components: 3 elaborated, 0 from the cache"),
        "{stderr}"
    );

    // Warm: the namespace is replayed from its entry, so no component is
    // elaborated and the one namespace is from the cache.
    run(&["A"]);
    let stderr = run(&["--timings", "A"]);
    assert!(stderr.contains("A (cached)"), "{stderr}");
    assert!(
        stderr.contains("components: 0 elaborated, 1 from the cache"),
        "{stderr}"
    );
}

/// A definition's generated equations are a declaration row of their own,
/// `A.f (equations)`, so a slow equation group isn't read as a slow
/// definition (SW-7099); `STITCHWORT_NO_EQUATIONS=1` leaves them out.
#[test]
fn check_timings_lists_equations_as_their_own_row() {
    let base = std::env::temp_dir().join(format!("stitchwort-timings-eqs-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace A\n\n\
         def f (n: Nat): Nat :=\n  if n = 0 then 1 else if n = 1 then 2 else 3\n",
    )
    .unwrap();
    let run = |equations: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command
            .args(["check", "--no-cache", "--timings=all", "A"])
            .current_dir(&dir);
        if !equations {
            command.env("STITCHWORT_NO_EQUATIONS", "1");
        }
        let out = command.output().expect("run stitchwort");
        assert!(out.status.success(), "{out:?}");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let stderr = run(true);
    for name in ["A.f ", "A.f (equations) "] {
        assert!(
            stderr.lines().any(|l| l.starts_with(name)),
            "{name:?} missing:\n{stderr}"
        );
    }
    let stderr = run(false);
    assert!(stderr.lines().any(|l| l.starts_with("A.f ")), "{stderr}");
    assert!(!stderr.contains("(equations)"), "{stderr}");
}

/// SW-8917: the steps taken aside (`Budget::aside`) have a table of their
/// own, with only the declarations that took some, and are part of the
/// `steps` column still. A type's derived instances look at their goals
/// aside; a sum of two numbers has nothing to look at.
#[test]
fn check_timings_tells_the_steps_taken_aside() {
    let path = source_file(
        "aside.sw",
        "type Refusal = | NoToken | UnknownToken (token: Nat)\n\n\
         def double (n: Nat): Nat := n + n\n",
    );
    let (rows, _) = declaration_rows(&path, "decls");
    let steps = |name: &str| rows.iter().find(|r| r.name == name).unwrap().steps;
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache", "--timings=all"])
        .arg(&path)
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let table: Vec<Vec<&str>> = stderr
        .lines()
        .skip_while(|l| !l.starts_with("steps aside "))
        .take_while(|l| !l.is_empty())
        .map(|l| l.split_whitespace().collect())
        .collect();
    assert_eq!(table[0], ["steps", "aside", "aside", "the", "rest"]);
    let refusal = table.iter().find(|r| r[0] == "Refusal").expect("Refusal");
    let [aside, rest] = [1, 2].map(|i| refusal[i].parse::<u64>().unwrap());
    assert!(aside > 0);
    assert_eq!(aside + rest, steps("Refusal"));
    assert!(steps("double") > 0);
    assert!(!table.iter().any(|r| r[0] == "double"), "{table:?}");
}
