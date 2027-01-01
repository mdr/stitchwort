//! `stitchwort uses` (SW-4158): who refers to a declaration, read off the
//! checked terms, so a short name defined in two namespaces is told apart.

use std::path::Path;
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};
use crate::temp_folder::TempFolder;

fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .arg(FRESH)
        .current_dir(cwd)
        .fresh_output()
}

/// [`stitchwort`] through the check cache, as a plain run does.
fn stitchwort_cached(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .fresh_output()
}

/// Namespaces `A` and `B` both define `x`; `A.useA` and `A.alsoA` refer to
/// `A.x`, `B.useB` to `B.x`, and `B.lonely` to nothing. In `B`, the theorem
/// `lonelyFact` is used by nothing, `testedFact` only by a test (through
/// `pick`), and `lonelyExample` is a closed example. `deadPing` and
/// `deadPong` refer only to each other, so `--unused` counts both as used
/// while `--dead` reports both unless one is a root.
fn project(name: &str) -> TempFolder {
    let dir = TempFolder::new(&format!("stitchwort-uses-{name}"));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace A\n\n\
         def x: Nat := 1\n\n\
         def useA: Nat := x + 1\n\n\
         theorem alsoA: x = 1 := byComputing\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/b.sw"),
        "namespace B\n\n\
         def x: Nat := 2\n\n\
         def useB: Nat := x + 2\n\n\
         def lonely: Nat := 3\n\n\
         theorem lonelyFact: x = 2 := byComputing\n\n\
         theorem testedFact: x = 2 := byComputing\n\n\
         theorem lonelyExample: x = 2 := byComputing\n\n\
         def pick (h: x = 2): Nat := 5\n\n\
         test \"facts\" := pick testedFact == 5\n\n\
         theorem deadPing ∀ (n: Nat): True := match n with\n  \
         | 0 => byComputing\n  \
         | Succ n => deadPong n\n\n\
         theorem deadPong ∀ (n: Nat): True := match n with\n  \
         | 0 => byComputing\n  \
         | Succ n => deadPing n\n",
    )
    .unwrap();
    dir
}

/// A namespace whose only file is not named after it: `Deep.Nest` lives in
/// `src/impl.sw`, so resolving it by a file path guessed from its name would
/// miss it.
fn project_in_a_differently_named_file(name: &str) -> TempFolder {
    let dir = TempFolder::new(&format!("stitchwort-uses-{name}"));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/impl.sw"),
        "namespace Deep.Nest\n\n\
         def x: Nat := 1\n\n\
         def useX: Nat := x + 1\n",
    )
    .unwrap();
    dir
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).to_string()
}

#[test]
fn uses_lists_only_the_users_of_the_named_declaration() {
    let dir = project("full");
    let out = stitchwort(&dir, &["uses", "A.x"]);
    let json = stitchwort(&dir, &["uses", "B.x", "--json"]);
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", text(&out.stderr));
    assert!(stdout.contains("`A.x` is used by 2:"), "{stdout}");
    assert!(stdout.contains("/src/a.sw:5"), "{stdout}");
    assert!(stdout.contains("/src/a.sw:7"), "{stdout}");
    assert!(!stdout.contains("B.useB"), "{stdout}");
    let json = text(&json.stdout);
    assert!(json.contains(r#""declaration":"B.useB""#), "{json}");
    assert!(!json.contains("A.useA"), "{json}");
}

#[test]
fn a_namespace_in_a_file_not_named_after_it_is_found_with_the_cache_warm() {
    let dir = project_in_a_differently_named_file("cached");
    // `check` fills the cache, so `uses` may report namespaces from their
    // entries instead of loading them.
    let check = stitchwort_cached(&dir, &["check"]);
    let out = stitchwort_cached(&dir, &["uses", "Deep.Nest.x"]);
    assert_eq!(check.status.code(), Some(0), "{}", text(&check.stderr));
    let stdout = text(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", text(&out.stderr));
    assert!(stdout.contains("`Deep.Nest.x` is used by 1:"), "{stdout}");
    assert!(stdout.contains("Deep.Nest.useX"), "{stdout}");
}

#[test]
fn a_short_name_in_two_namespaces_is_ambiguous_and_a_unique_one_works() {
    let dir = project("short");
    let ambiguous = stitchwort(&dir, &["uses", "x"]);
    let unique = stitchwort(&dir, &["uses", "lonely"]);
    let unused = stitchwort(&dir, &["uses", "--unused", "B"]);
    let stderr = text(&ambiguous.stderr);
    assert_eq!(ambiguous.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("`A.x`") && stderr.contains("`B.x`"),
        "{stderr}"
    );
    assert!(text(&unique.stdout).contains("`B.lonely` is used by nothing"));
    let unused = text(&unused.stdout);
    assert!(
        unused.contains("B.lonely") && unused.contains("B.useB"),
        "{unused}"
    );
    assert!(!unused.contains("B.x  "), "{unused}");
    assert!(unused.contains("B.lonelyFact"), "{unused}");
    assert!(!unused.contains("B.testedFact"), "{unused}");
    assert!(!unused.contains("B.lonelyExample"), "{unused}");
}

#[test]
fn dead_lists_a_pair_of_theorems_that_only_refer_to_each_other() {
    let dir = project("dead");
    let unused = stitchwort(&dir, &["uses", "--unused", "B"]);
    let dead = stitchwort(&dir, &["uses", "--unused", "--dead", "B"]);
    let rooted = stitchwort(
        &dir,
        &["uses", "--unused", "--dead", "B", "--root", "B.deadPing"],
    );
    assert_eq!(unused.status.code(), Some(0), "{}", text(&unused.stderr));
    assert_eq!(dead.status.code(), Some(0), "{}", text(&dead.stderr));
    assert_eq!(rooted.status.code(), Some(0), "{}", text(&rooted.stderr));
    let unused = text(&unused.stdout);
    assert!(
        !unused.contains("B.deadPing") && !unused.contains("B.deadPong"),
        "{unused}"
    );
    let dead = text(&dead.stdout);
    assert!(
        dead.contains("B.deadPing") && dead.contains("B.deadPong"),
        "{dead}"
    );
    let rooted = text(&rooted.stdout);
    assert!(
        !rooted.contains("B.deadPing") && !rooted.contains("B.deadPong"),
        "{rooted}"
    );
}

/// SW-5236: `restated` writes `firstBig`'s clause lambda again, which makes it
/// `firstBig`'s helper, and is a user of what the lambda calls all the same.
/// `foundIn` mentions that helper too, by its proof, but writes no lambda.
#[test]
fn a_clause_lambda_written_again_uses_what_it_calls() {
    let dir = TempFolder::new("stitchwort-uses-lambda");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace A\n\nimport Std (List)\n\n\
         def isBig2 (n: Nat): Bool := n > 2\n\n\
         def firstBig (xs: List Nat): Option Nat := xs.find (match | p => isBig2 p)\n\n\
         theorem restated ∀ (xs: List Nat) (none: firstBig xs = None)\n    \
         : xs.find (match | p => isBig2 p) = None := none\n\n\
         theorem foundIn ∀ (xs: List Nat) (x: Nat) (found: firstBig xs = Some x): x ∈ xs :=\n  \
         let (_, member) := List.findSome xs _ x found\n  member\n",
    )
    .unwrap();
    for _ in 0..2 {
        let out = stitchwort_cached(&dir, &["uses", "A.isBig2"]);
        let stdout = text(&out.stdout);
        assert!(
            stdout.contains("`A.isBig2` is used by 2:"),
            "{stdout}{}",
            text(&out.stderr)
        );
        assert!(stdout.contains("A.firstBig "), "{stdout}");
        assert!(stdout.contains("A.restated "), "{stdout}");
    }
}

/// As [`a_clause_lambda_written_again_uses_what_it_calls`], where the lambda
/// reaches the definition by an operator and so never writes its name, and is
/// written again with another name for what it binds.
#[test]
fn a_clause_lambda_written_again_uses_what_its_operators_call() {
    let dir = TempFolder::new("stitchwort-uses-operator");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace A\n\nimport Std (List, Ord)\n\n\
         type Item = { price: Nat }\n\n\
         theorem Item.same ∀ (x y: Item) (h: x.price = y.price): x = y := match x, y with\n  \
         | { price = p1 }, { price = p2 } => rewrite h\n\n\
         instance Item.instOrd: Ord Item := Ord.byKey ((item: Item) => item.price) Item.same\n\n\
         def firstLow (k: Item) (xs: List Item): Option Item := xs.find (match | p => p < k)\n\n\
         theorem restated ∀ (k: Item) (xs: List Item) (none: firstLow k xs = None)\n    \
         : xs.find (match | item => item < k) = None := none\n\n\
         theorem foundIn ∀ (k: Item) (xs: List Item) (x: Item) (found: firstLow k xs = Some x)\n    \
         : x ∈ xs :=\n  let (_, member) := List.findSome xs _ x found\n  member\n",
    )
    .unwrap();
    let out = stitchwort_cached(&dir, &["uses", "A.Item.instOrd"]);
    let stdout = text(&out.stdout);
    assert!(
        stdout.contains("`A.Item.instOrd` is used by 2:"),
        "{stdout}{}",
        text(&out.stderr)
    );
    assert!(stdout.contains("A.firstLow "), "{stdout}");
    assert!(stdout.contains("A.restated "), "{stdout}");
}

/// The local definition `go` is refused once in the arm after `| 3 =>`
/// (its `n` has no mark there) and defined again with the marks kept
/// (SW-7343): the kernel holds both `E.localDef.go`, and only the second is
/// the one the scope names. `uses` doesn't list the abandoned one.
#[test]
fn an_abandoned_local_definition_is_not_listed_as_unused_or_dead() {
    let dir = TempFolder::new("stitchwort-uses-retry");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/e.sw"),
        "namespace E\n\n\
         import Std (Nat, auto)\n\n\
         def apart (n: Nat) [auto ok: n ≠ 3]: Nat := n\n\n\
         def localDef (n: Nat): Nat := match n with\n  \
         | 3 => 0\n  \
         | _ =>\n    \
         def go (k: Nat): n ≠ 3 := auto\n    \
         let p: n ≠ 3 := go 0\n    \
         1\n",
    )
    .unwrap();
    let unused = stitchwort(&dir, &["uses", "--unused", "E"]);
    let dead = stitchwort(&dir, &["uses", "--unused", "--dead", "E"]);
    let unused = text(&unused.stdout);
    let dead = text(&dead.stdout);
    assert!(!unused.contains("E.localDef.go"), "{unused}");
    assert_eq!(dead.matches("E.localDef.go").count(), 1, "{dead}");
}

/// `B` names the time of `A.pick`, whose cost at `Item`'s order mentions
/// `Item.key`, which `A.pick` doesn't, and of `A.climb`, which nothing else
/// uses. The time functions are in `B`'s range of definitions when it is
/// checked from source, and in none when it is replayed. `Lap.time` and
/// `race.time` have a time function's name, but are `B`'s own definitions.
fn timed_project(name: &str) -> TempFolder {
    let dir = TempFolder::new(&format!("stitchwort-uses-{name}"));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/A.sw"),
        "namespace A\n\nimport Std (Eq, Nat, Ord, Ordering, Pair, Text)\n\n\
         type Item = { name: Text, price: Nat }\n\n\
         def Item.key (item: Item): (Nat, Text) := (item.price, item.name)\n\n\
         theorem Item.keyInjective ∀ (x y: Item) (h: x.key = y.key): x = y := match x, y with\n  \
         | { name = n1, price = p1 }, { name = n2, price = p2 } => \
         rewrite Eq.cong Pair.fst h, Eq.cong Pair.snd h\n\n\
         instance Item.instOrd: Ord Item := Ord.byKey ((item: Item) => item.key) Item.keyInjective\n\n\
         def pick (n: Nat) (a b: Item): Ordering :=\n  \
         let k := match n with\n    \
         | Zero => Ord.compare a b\n    \
         | Succ j => match j with\n      \
         | Zero => Ord.compare b a\n      \
         | Succ i => Less\n  \
         k\n\n\
         def climb (n: Nat): Nat := n + 1\n\n\
         def idle (n: Nat): Nat := n + 2\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/B.sw"),
        "namespace B\n\nimport Std (Nat)\nimport A (Item, climb, pick)\n\n\
         def seconds (n: Nat): Nat := n + 60\n\n\
         type Lap = { length: Nat }\n\n\
         def Lap.time (lap: Lap): Nat := seconds lap.length\n\n\
         def race (n: Nat): Nat :=\n  \
         def time (k: Nat): Nat := seconds k\n  \
         time n\n\n\
         theorem pickTime ∀ (n: Nat) (a b: Item): pick.time n a b = pick.time n a b := byComputing\n\n\
         theorem climbTime: climb.time 0 = climb.time 0 := byComputing\n",
    )
    .unwrap();
    dir
}

/// A time function is no user, and naming `f.time` is a use of `f`, whether
/// the namespace that named it first is checked or replayed (SW-9081).
#[test]
fn time_functions_dont_change_who_uses_what_with_the_cache() {
    let dir = timed_project("time");
    let names = |users: &serde_json::Value| -> String {
        let users = users.as_array().unwrap_or_else(|| panic!("{users}"));
        let names = users.iter().map(|u| u["declaration"].as_str().unwrap());
        names.collect::<Vec<_>>().join(" ")
    };
    let ask = |asked: &[&str], extra: &[&str]| -> serde_json::Value {
        let out = stitchwort_cached(&dir, &[&["uses", "--json"], asked, extra].concat());
        serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{out:?}"))
    };
    let answers = |extra: &[&str]| {
        let used = ask(&["A.Item.key", "A.pick", "A.climb", "B.seconds"], extra);
        let used = used["declarations"].as_array().unwrap();
        let mut answers: Vec<_> = used.iter().map(|d| names(&d["users"])).collect();
        answers.push(names(&ask(&["--unused", "A"], extra)["unused"]));
        answers.push(names(&ask(&["--unused", "--dead", "A"], extra)["dead"]));
        answers
    };
    let runs = [
        ("from source", answers(&["--no-project-cache"])),
        ("a first check", answers(&[])),
        ("replayed", answers(&[])),
    ];
    let expected = [
        "A.Item.instOrd A.Item.keyInjective",
        "B.pickTime",
        "B.climbTime",
        "B.Lap.time B.race.time",
        "A.idle",
        "A.idle",
    ];
    for (how, answers) in runs {
        assert_eq!(answers, expected, "{how}");
    }
}

/// What the compiler makes from a recursive definition (its equations, its
/// `induct`, a lifted `match`) mentions it, and is no user of it: one that
/// only its own recursion uses is unused and dead (SW-9087). One whose
/// equation a theorem names is used, as are two that call each other, which
/// `--dead` lists all the same.
#[test]
fn a_definition_only_its_own_recursion_uses_is_unused() {
    let dir = TempFolder::new("stitchwort-uses-own");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/R.sw"),
        "namespace R\n\n\
         def climb (n: Nat): Nat := match n with\n  \
         | Zero => 0\n  \
         | Succ k => climb k + 1\n\n\
         def nested (n: Nat): Nat := match n with\n  \
         | Zero => 0\n  \
         | Succ k =>\n    \
         let below := match nested k with\n      \
         | Zero => 1\n      \
         | Succ j => j\n    \
         below + 1\n\n\
         def halve (n: Nat): Nat decreasing n :=\n  \
         if small: n < 2 then 0 else halve (n - 2) + 1\n\n\
         def named (n: Nat): Nat := match n with\n  \
         | Zero => 7\n  \
         | Succ k => named k\n\n\
         theorem namedEquationExample: 1 = 1 :=\n  \
         let same := named.eq1\n  \
         byComputing\n\n\
         def ping (n: Nat): Nat := match n with\n  \
         | Zero => 0\n  \
         | Succ k => pong k\n\n\
         def pong (n: Nat): Nat := match n with\n  \
         | Zero => 0\n  \
         | Succ k => ping k\n",
    )
    .unwrap();
    let unused = stitchwort(&dir, &["uses", "--unused", "R", "--json"]);
    let dead = stitchwort(&dir, &["uses", "--unused", "--dead", "R", "--json"]);
    let names = ["R.climb", "R.nested", "R.halve", "R.named", "R.ping"];
    let used = stitchwort(&dir, &[&["uses", "--json"], &names[..]].concat());
    let answer = |out: &Output| -> serde_json::Value {
        serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{out:?}"))
    };
    let listed = |users: &serde_json::Value| -> String {
        let users = users.as_array().unwrap_or_else(|| panic!("{users}"));
        let names = users.iter().map(|u| u["declaration"].as_str().unwrap());
        names.collect::<Vec<_>>().join(" ")
    };
    let used = answer(&used);
    let users = used["declarations"].as_array().unwrap().iter();
    let users: Vec<_> = users.map(|d| listed(&d["users"])).collect();
    assert_eq!(users, ["", "", "", "R.namedEquationExample", "R.pong"]);
    let unused = listed(&answer(&unused)["unused"]);
    assert_eq!(unused, "R.climb R.halve R.nested");
    let dead = listed(&answer(&dead)["dead"]);
    assert_eq!(dead, "R.climb R.halve R.nested R.ping R.pong");
}

/// A namespace the project doesn't have holds nothing unused, which isn't an
/// answer to the question (SW-9333).
#[test]
fn unused_in_a_namespace_the_project_does_not_have_is_an_error() {
    let dir = project("unused-unknown");
    for names in [&["Nope"][..], &["B", "Nope"], &["--dead", "Nope"]] {
        let args: Vec<&str> = ["uses", "--unused"].iter().chain(names).copied().collect();
        let out = stitchwort(&dir, &args);
        let stderr = text(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{names:?}: {stderr}");
        assert!(stderr.contains("there's no namespace `Nope`"), "{stderr}");
        assert!(out.stdout.is_empty(), "{names:?}: {}", text(&out.stdout));
    }
}
