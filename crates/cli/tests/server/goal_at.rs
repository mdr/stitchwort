//! `stitchwort goal --at FILE:LINE[:COL]` (SW-2779, docs/proposals/
//! goal-at-any-point.md stages 2 and 3), end to end with the built command:
//! the goal at a proof point, the steps of a proof (SW-2780), the expected
//! type at a program point, no answer,
//! the JSON object, and a file of a project.

use std::path::Path;
use std::process::{Command, Stdio};

use serde_json::Value;
use stitchwort_driver::driver::{LibraryReader, fill_library_cache};

use crate::temp_folder::TempFolder;

const FILE: &str = "\
import Std (Nat)

def bump (n: Nat): Nat :=
  let m := n + 1
  m + 2

-- a comment
theorem swap (a: Nat) (b: Nat): a + b = b + a :=
  rewrite Nat.addComm a b then byComputing
";

/// A fresh folder for one test.
fn folder(name: &str) -> TempFolder {
    TempFolder::new(&format!("stitchwort-goal-{name}"))
}

/// Runs `stitchwort goal ARGS` in `cwd`: (exit code, stdout, stderr).
fn goal(cwd: &Path, args: &[&str]) -> (i32, String, String) {
    // The language server's tests' (`shared_cache` in lsp.rs), whose entries
    // hold more than this command needs.
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lsp-check-cache");
    // Full already when nextest runs this (`dev/warm-server-tests`).
    fill_library_cache(&cache, 64 << 20, LibraryReader::Editor).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("goal")
        .args(args)
        .arg("--cache-dir")
        .arg(&cache)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// A proof point shows `⊢`, a program point `expected`, a comment nothing;
/// a line without a column is its first character; JSON has the same.
#[test]
fn goal_at() {
    let dir = folder("file");
    std::fs::write(dir.join("t.sw"), FILE).unwrap();
    let (code, out, err) = goal(&dir, &["--at", "t.sw:9"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "t.sw:9:3\nin `swap`, rule 1 of 1 of `rewrite`\n  a: Nat\n  b: Nat\n  before ⊢ a + b = b + a\n  rule   a + b = b + a\n  after  ⊢ b + a = b + a\n"
    );
    // Inside the rewrite's body: the goal after the rule.
    let (code, out, _) = goal(&dir, &["--at", "t.sw:9:30"]);
    assert_eq!(code, 0);
    assert!(out.ends_with("  ⊢ b + a = b + a\n"), "{out}");
    let (code, out, err) = goal(&dir, &["--at", "t.sw:5"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "t.sw:5:3\nin `bump`\n  n: Nat\n  m: Nat := n + 1\n  has type Nat\n"
    );
    let (code, out, err) = goal(&dir, &["--at", "t.sw:7"]);
    assert_eq!(code, 2, "{out}");
    assert!(err.contains("no goal at t.sw:7:1"), "{err}");
    let (code, out, _) = goal(&dir, &["--at", "t.sw:7", "--json"]);
    assert_eq!(code, 2);
    let none: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(none["context"], Value::Null);
    assert_eq!(none["at"]["line"], 7);
    let (code, out, _) = goal(&dir, &["--at", "t.sw:9", "--json"]);
    assert_eq!(code, 0);
    let answer: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(answer["version"], 2);
    assert_eq!(answer["context"]["targetComputed"], Value::Null);
    assert_eq!(
        answer["at"],
        serde_json::json!({"file": "t.sw", "line": 9, "column": 3})
    );
    let context = &answer["context"];
    assert_eq!(context["kind"], "proof");
    assert_eq!(context["target"], "b + a = b + a");
    assert_eq!(context["checked"], true);
    assert_eq!(
        context["locals"][1],
        serde_json::json!({"name": "b", "type": "Nat"})
    );
    assert_eq!(context["range"]["line"], 9);
    assert_eq!(answer["declaration"], "swap");
    // Line 9 starts at `rewrite`, whose keyword shows its rule's step (SW-2930).
    assert_ne!(context["step"], Value::Null);
    let (_, out, _) = goal(&dir, &["--at", "t.sw:5", "--json"]);
    let answer: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(answer["context"]["kind"], "program");
    assert_eq!(answer["context"]["locals"][1]["value"], "n + 1");
}

/// A goal in a match arm whose call is too costly to compute for printing
/// is printed as written, not as `…` (SW-7489).
#[test]
fn goal_at_prints_a_costly_call_as_written() {
    let dir = folder("costly");
    let file = "\
import Std (Nat)

def sumTo: Nat -> Nat
  | 0 => 0
  | Succ n => Succ n + sumTo n

type Big: Nat -> Type =
  | Mk (n: Nat): Big n

def use2 (b: Bool): Big (sumTo 120000 % 10) := match b with
  | True => ?
  | False => Mk 0
";
    std::fs::write(dir.join("b.sw"), file).unwrap();
    let (code, out, err) = goal(&dir, &["--at", "b.sw:11:13"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        out.ends_with("  expected Big (sumTo 120000 % 10)\n"),
        "{out}"
    );
    // The open goal that `check` reports says the same.
    let check = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache", "b.sw"])
        .current_dir(&dir)
        .output()
        .expect("run stitchwort");
    let report = String::from_utf8_lossy(&check.stderr);
    assert!(report.contains("⊢ Big (sumTo 120000 % 10)"), "{report}");
}

/// A goal is printed as written, and under it what it computes to when that
/// prints differently (D3522), in the text and as `targetComputed`.
#[test]
fn goal_at_prints_as_written_then_computes_to() {
    let dir = folder("computes");
    let file = "\
import Std (Nat)

def double: Nat → Nat
  | 0 => 0
  | Succ k => Succ (Succ (double k))

theorem dbl (n: Nat): double (Succ n) = Succ (Succ (double n)) := ?
";
    std::fs::write(dir.join("c.sw"), file).unwrap();
    let (code, out, err) = goal(&dir, &["--at", "c.sw:7:65"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "c.sw:7:65\nin `dbl`, the statement\n  n: Nat\n  ⊢ double (Succ n) = Succ (Succ (double n))\n  \
         computes to Succ (Succ (double n)) = Succ (Succ (double n))\n"
    );
    let (_, out, _) = goal(&dir, &["--at", "c.sw:7:65", "--json"]);
    let answer: Value = serde_json::from_str(&out).unwrap();
    let context = &answer["context"];
    assert_eq!(
        context["target"],
        "double (Succ n) = Succ (Succ (double n))"
    );
    assert_eq!(
        context["targetComputed"],
        "Succ (Succ (double n)) = Succ (Succ (double n))"
    );
}

/// Bad arguments exit 2, a file that doesn't parse 1.
#[test]
fn goal_at_errors() {
    let dir = folder("errors");
    std::fs::write(dir.join("t.sw"), FILE).unwrap();
    std::fs::write(dir.join("bad.sw"), "theorem t (: := \n").unwrap();
    for at in ["t.sw", "t.sw:0", "t.sw:99", "missing.sw:1"] {
        let (code, _, err) = goal(&dir, &["--at", at]);
        assert_eq!(code, 2, "{at}: {err}");
        assert!(err.starts_with("error:"), "{at}: {err}");
    }
    let (code, out, _) = goal(&dir, &["--at", "t.sw:99", "--json"]);
    assert_eq!(code, 2);
    let error: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(error["error"]["code"], "E-GOAL-AT");
    let (code, _, err) = goal(&dir, &["--at", "bad.sw:1"]);
    assert_eq!(code, 1, "{err}");
}

/// A goal at a `match` that takes a proof written in its goal out as a
/// variable shows the proof as written (`h n`), not by the compiler-made
/// variable's name, which reads as a bare `proof` (SW-6922).
#[test]
fn goal_at_shows_a_taken_out_proof_as_written() {
    let dir = folder("taken-proof");
    let file = "\
import Std (Option, Void)

theorem withTerm ∀ (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat):
    Some ((f n).get (h n)) = f n :=
  match f n with
    | None => ?
    | Some k => ?

";
    std::fs::write(dir.join("t.sw"), file).unwrap();
    let (code, out, err) = goal(&dir, &["--at", "t.sw:6:15"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        out.contains("⊢ Some (Option.get None (h n)) = None"),
        "{out}"
    );
    assert!(!out.contains("proof byComputing"), "{out}");
    let (code, out, err) = goal(&dir, &["--at", "t.sw:6:15", "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    let answer: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        answer["context"]["target"],
        "Some (Option.get None (h n)) = None"
    );
}

/// A file of a small project is read in the project, from any folder.
#[test]
fn goal_at_in_a_project() {
    let folder = folder("project");
    let dir = folder.join("tiny");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "# for the goal --at tests\n").unwrap();
    std::fs::write(
        dir.join("src/tiny.sw"),
        "namespace Tiny\n\nimport Std (Nat)\n\n\
         theorem swap (a: Nat) (b: Nat): a + b = b + a :=\n  rewrite Nat.addComm a b then byComputing\n",
    )
    .unwrap();
    let (code, out, err) = goal(&folder, &["--at", "tiny/src/tiny.sw:6"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        out.ends_with(
            "  before ⊢ a + b = b + a\n  rule   a + b = b + a\n  after  ⊢ b + a = b + a\n"
        ),
        "{out}"
    );
    let (code, out, _) = goal(&dir, &["--at", "src/tiny.sw:1"]);
    assert_eq!(code, 2, "{out}");
}

const STEPS: &str = "\
import Std (Nat)

theorem multN0M0 (p q: Nat): p * 0 + q * 0 = 0 :=
  rewrite Nat.mulZero p, Nat.mulZero q then byComputing

theorem addZeroLeft (n: Nat): 0 + n = n :=
  match n with
    | Zero => byComputing
    | Succ k => byComputing

theorem chain (a b c: Nat) (h1: a = b) (h2: b = c): a = c :=
  calc a
    _ = b := h1
    _ = c := h2

theorem swap (p q: Prop): p ∧ q → q ∧ p :=
  pq =>
    let left := And.left pq
    Both (And.right pq) left

def pick (b: Bool) (n: Nat): Nat :=
  if h: b then n else 0

theorem atH (a b c: Nat) (h1: a = b) (h2: b = c): a = c :=
  rewrite h2 at h1 then h1

theorem broken (n: Nat): n + 1 = Succ n :=
  Nat.nope n

def widen (n: Nat): Int := n

theorem addZero (n: Nat): n + 0 = n := byComputing

theorem middle (a b: Nat) (h1: a = b) (h2: b = 2): a = 2 :=
  calc a
    _ = b := h1
    _ = 1 + 1 := h2
    _ = 2
";

/// `goal --at` at `at` in [`STEPS`], as text, less its first line (the
/// point).
fn step_at(dir: &Path, at: &str) -> String {
    let (code, out, err) = goal(dir, &["--at", &format!("s.sw:{at}")]);
    assert_eq!(code, 0, "{at}: {out}{err}");
    out.split_once('\n').unwrap().1.to_string()
}

/// Each form of step (docs/proposals/goal-at-any-point.md §3.1): the goal
/// before it, what it adds, and the goal after it.
#[test]
fn goal_at_steps() {
    let dir = folder("steps");
    std::fs::write(dir.join("s.sw"), STEPS).unwrap();
    // Each rule of a chain: the goal it rewrote, the rule as used, the goal
    // it left.
    assert_eq!(
        step_at(&dir, "4:26"),
        "in `multN0M0`, rule 2 of 2 of `rewrite`\n  p: Nat\n  q: Nat\n  \
         before ⊢ q * 0 = 0\n  rule   q * 0 = 0\n  after  ⊢ 0 = 0\n"
    );
    // An arm's pattern: the `match`'s goal, the pattern's variables, the
    // arm's goal.
    assert_eq!(
        step_at(&dir, "9:7"),
        "in `addZeroLeft`, arm 2 of 2, `| Succ k`\n  + k: Nat\n  \
         before ⊢ n = n\n  after  ⊢ Succ k = Succ k\n"
    );
    assert!(
        step_at(&dir, "7:3").starts_with("in `addZeroLeft`, `match` with 2 arms\n"),
        "on `match`"
    );
    // A calc line: what the lines before prove, and the line's statement.
    assert_eq!(
        step_at(&dir, "14:5"),
        "in `chain`, line 2 of 2 of `calc`, `_ = c`\n  a: Nat\n  b: Nat\n  c: Nat\n  \
         h1: a = b\n  h2: b = c\n  so far a = b\n  line   ⊢ b = c\n"
    );
    // In the line's proof, the expression's own goal.
    assert!(step_at(&dir, "13:14").starts_with("in `chain`\n"));
    assert!(
        step_at(&dir, "17:3")
            .ends_with("  + pq: p ∧ q\n  before ⊢ p ∧ q → q ∧ p\n  after  ⊢ q ∧ p\n"),
        "a lambda's parameter"
    );
    assert!(
        step_at(&dir, "18:9").contains("in `swap`, `let left`\n")
            && step_at(&dir, "18:9").contains("  + left: p\n"),
        "a `let` of a proof shows its statement only"
    );
    assert!(
        step_at(&dir, "22:20")
            .starts_with("in `pick`, `else` of `if`\n  b: Bool\n  n: Nat\n  + h: ¬b\n")
    );
    // `rewrite … at h` rewrites `h`'s type.
    assert!(
        step_at(&dir, "25:11")
            .ends_with("  before h1: a = b\n  rule   b = c\n  after  h1: a = c\n"),
        "at h"
    );
    // In a signature: the statement, with the parameters in scope.
    assert_eq!(
        step_at(&dir, "6:10"),
        "in `addZeroLeft`, the statement\n  n: Nat\n  ⊢ n = n\n"
    );
}

/// A rewrite's step keeps a sum's written form: `a + 1` before prints
/// `b + 1` after, not `Succ b`, while a `Succ` written as one stays `Succ`
/// (SW-2924).
#[test]
fn goal_at_rewrite_step_keeps_sums_as_written() {
    let dir = folder("rewrite-sums");
    let file = "\
def f (n: Nat): Nat := n * 2

theorem sumStep ∀ (a b: Nat) (same: a = b): f (a + 1) = f (b + 1) :=
  rewrite same

theorem succStep ∀ (a b: Nat) (same: a = b): Succ a = Succ b :=
  rewrite same
";
    std::fs::write(dir.join("s.sw"), file).unwrap();
    assert_eq!(
        step_at(&dir, "4:3"),
        "in `sumStep`, rule 1 of 1 of `rewrite`\n  a: Nat\n  b: Nat\n  \
         same: a = b\n  before ⊢ f (a + 1) = f (b + 1)\n  rule   a = b\n  \
         after  ⊢ f (b + 1) = f (b + 1)\n"
    );
    assert_eq!(
        step_at(&dir, "7:3"),
        "in `succStep`, rule 1 of 1 of `rewrite`\n  a: Nat\n  b: Nat\n  \
         same: a = b\n  before ⊢ Succ a = Succ b\n  rule   a = b\n  \
         after  ⊢ Succ b = Succ b\n"
    );
}

/// A `calc` line with a `:=` shows its own statement, not the chain's end:
/// the previous value is computed (`_` stands for it) but the line's own
/// right side stays as written, even when it computes to something else
/// (SW-2942).
#[test]
fn goal_at_calc_middle_line() {
    let dir = folder("calc-middle");
    std::fs::write(dir.join("s.sw"), STEPS).unwrap();
    assert_eq!(
        step_at(&dir, "37:5"),
        "in `middle`, line 2 of 3 of `calc`, `_ = 1 + 1`\n  a: Nat\n  b: Nat\n  \
         h1: a = b\n  h2: b = 2\n  so far a = b\n  line   ⊢ b = 1 + 1\n         computes to b = 2\n"
    );
    // The last line still computes the previous value: `1 + 1` is `2`.
    assert_eq!(
        step_at(&dir, "38:5"),
        "in `middle`, line 3 of 3 of `calc`, `_ = 2`\n  a: Nat\n  b: Nat\n  \
         h1: a = b\n  h2: b = 2\n  so far a = 2\n  line   ⊢ 2 = 2\n"
    );
}

/// A failing expression has the goal it was checked against; a program
/// point whose type differs from the one expected shows both (D3499);
/// `byComputing` shows its goal as a `?` there would.
#[test]
fn goal_at_failing_and_has_type() {
    let dir = folder("failing");
    std::fs::write(dir.join("s.sw"), STEPS).unwrap();
    assert_eq!(
        step_at(&dir, "28:3"),
        "in `broken`\n  n: Nat\n  ⊢ n + 1 = Succ n\n"
    );
    assert_eq!(
        step_at(&dir, "30:28"),
        "in `widen`\n  n: Nat\n  expected Int\n  has type Nat\n"
    );
    // `n + 0` computes as it is elaborated, so the goal reads `n = n`, as
    // `?` in place of `byComputing` reads it (SW-2791).
    assert_eq!(
        step_at(&dir, "32:41"),
        "in `addZero`\n  n: Nat\n  ⊢ n = n\n"
    );
    let (code, out, _) = goal(&dir, &["--at", "s.sw:30:28", "--json"]);
    assert_eq!(code, 0);
    let answer: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(answer["context"]["target"], "Int");
    assert_eq!(answer["context"]["hasType"], "Nat");
    let (_, out, _) = goal(&dir, &["--at", "s.sw:4:26", "--json"]);
    let answer: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(answer["declaration"], "multN0M0");
    let step = &answer["context"]["step"];
    assert_eq!(step["form"], "rewriteRule");
    assert_eq!(
        (&step["index"], &step["of"]),
        (&Value::from(2), &Value::from(2))
    );
    assert_eq!(step["before"], "q * 0 = 0");
    assert_eq!(step["rule"], "q * 0 = 0");
    assert_eq!(step["after"], "0 = 0");
    assert_eq!(step["range"]["column"], 26);
}

/// A body whose first attempt is undone (a local definition makes
/// `local_retries` loop) used to leave the probe a context whose
/// metavariables no longer existed, and the answer panicked (SW-3322).
#[test]
fn goal_at_after_an_undone_attempt() {
    let dir = folder("undone");
    std::fs::write(
        dir.join("w.sw"),
        r#"import Std (List, Nat, Char, Bool)

ability Src (t: Type) where
  next: () → {Src t} t

def Ph (u: Type) (n: Nat): Prop := n = n
theorem ph ∀ (p: () → {Src t} a) (n: Nat): Ph t n := byComputing
def natSrc(): {Src Nat} Nat := Src.next()
def double (n: Nat): Nat := n + n
theorem wrap2 ∀ [k: Nat] (f: Nat → Nat) (g: Nat → Nat → Nat) (y: double k <= 0) (x: Ph Char k): Ph Char k := x
theorem w2: Ph Char 0 :=
  def go (n: Nat): Nat := n + 1
  wrap2 (x => go x) (double y => y) (Nat.leRefl 0) (ph natSrc 0)
"#,
    )
    .unwrap();
    let (code, out, err) = goal(&dir, &["--at", "w.sw:13:62"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(out, "w.sw:13:62\nin `w2`\n  expected () → {Src Nat} Nat\n");
}

/// Two types of a file share a constructor name, so the goal at a point
/// writes it with its type, which pastes back (D3615, SW-3397).
#[test]
fn goal_at_writes_a_clashing_constructor_with_its_type() {
    let dir = folder("clash");
    let file = "\
type Token =
  | Str (text: Text)
  | Name (text: Text)

type Doc =
  | Str (text: Text)
  | Line

theorem same (t: Text): Doc.Str t = Doc.Str t := ?
";
    std::fs::write(dir.join("t.sw"), file).unwrap();
    let (code, out, err) = goal(&dir, &["--at", "t.sw:9:50"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("⊢ Doc.Str t = Doc.Str t"), "{out}");
}

/// A product on the right of a sum is not bracketed (`*` binds tighter),
/// while operands that need them keep theirs: a right-nested same-level
/// operator, a sum under a product, mixed `/` and `*` (SW-2802).
#[test]
fn goal_at_brackets_only_where_needed() {
    let dir = folder("brackets");
    let shapes = [
        "p * 0 + q * 0 = 0",
        "p + q * r = 0",
        "p - q * r = 0",
        "p - (q - r) = 0",
        "p - q - r = 0",
        "p + (q + r) = 0",
        "p * (q + r) = 0",
        "(p + q) * r = 0",
        "p * (q * r) = 0",
        "p / (q * r) = 0",
        "p - (q + r) = 0",
        "p + (q - r) = 0",
    ];
    let mut file = String::from("import Std (Nat)\n\n");
    for (i, shape) in shapes.iter().enumerate() {
        file.push_str(&format!("theorem t{i} (p q r: Nat): {shape} := ?\n"));
    }
    std::fs::write(dir.join("b.sw"), &file).unwrap();
    for (i, shape) in shapes.iter().enumerate() {
        let line = i + 3;
        let column = file.lines().nth(line - 1).unwrap().len() - 1;
        let (code, out, err) = goal(&dir, &["--at", &format!("b.sw:{line}:{column}")]);
        assert_eq!(code, 0, "{shape}: {out}{err}");
        assert!(out.contains(&format!("⊢ {shape}\n")), "{shape}: {out}");
    }
}

/// The cursor on the signature of a def written with bar arms is on no
/// goal: the type the equations compiler checks its rows against is
/// generated, and was shown there (SW-2803).
#[test]
fn goal_at_on_a_signature_of_a_def_with_arms_shows_no_generated_type() {
    let dir = folder("signature");
    let file = "\
import Std (Nat)

def half: Nat → Nat
  | 0 => 0
  | 1 => 0
  | Succ (Succ k) => Succ (half k)
";
    std::fs::write(dir.join("h.sw"), file).unwrap();
    let (code, out, err) = goal(&dir, &["--at", "h.sw:3:5"]);
    assert_eq!(code, 2, "{out}{err}");
    assert!(err.contains("no goal at h.sw:3:5"), "{err}");
    // The arms still answer.
    let (code, out, err) = goal(&dir, &["--at", "h.sw:6:5"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("in `half`, arm, `| Succ (Succ k)`"), "{out}");
}

/// The line of `file` (a library file's path under `std/`) that has `text`
/// in it, 1-based.
fn std_line(file: &str, text: &str) -> usize {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let source = std::fs::read_to_string(path.join(file)).unwrap();
    1 + source
        .lines()
        .position(|l| l.contains(text))
        .unwrap_or_else(|| panic!("{file} has no line with `{text}`"))
}

/// A point in the standard library's own files has an answer: in a library
/// file and in a core one, whose positions are in the file, not in the
/// core's joined text (SW-3595).
#[test]
fn goal_at_in_the_standard_library() {
    let dir = folder("std");
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let line = std_line("Nat/Arith.sw", "_ = (b + c) * a");
    let at = format!("{}:{line}", std.join("Nat/Arith.sw").display());
    let (code, out, err) = goal(&dir, &["--at", &at]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("in `Nat.mulDistribLeft`"), "{out}");

    let line = std_line("core/Decidable.sw", "Bool.falseNotTrue (Eq.trans e.flipped");
    let at = format!("{}:{line}", std.join("core/Decidable.sw").display());
    let (code, out, err) = goal(&dir, &["--at", &at, "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    let answer: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(answer["declaration"], "Decidable.refute", "{out}");
    assert_eq!(
        answer["context"]["range"]["line"].as_u64(),
        Some(line as u64),
        "{out}"
    );
}

/// `goal --at` lists the facts without a name that `check` lists for a `?`
/// at the same place: a guard's, what the arms above rule out, and what the
/// case of a `cases` says; on a step of a proof too, and in the JSON
/// (SW-8293).
#[test]
fn goal_at_lists_the_facts_without_a_name() {
    let dir = folder("facts");
    let file = "\
import Std (Bool, Nat)

theorem guard (p: Nat → Bool) (n: Nat): p n = p n :=
  if p n then ? else calc p n
    _ = p n := byComputing

def arm (m: Nat): Nat := match m with
  | 5 => 1
  | k => ?

theorem split (p: Nat → Bool) (q: Nat → Prop) (n: Nat): q n :=
  let b := p n
  cases b then ?
";
    std::fs::write(dir.join("f.sw"), file).unwrap();
    for (at, facts) in [
        ("4:15", "  n: Nat\n  _: p n\n  ⊢ "),
        ("5:5", "  n: Nat\n  _: ¬p n\n  line "),
        ("9:10", "  k: Nat\n  k ≠ 5\n  expected Nat"),
        ("13:16", "  b: Bool := p n\n  _: p n\n  ⊢ "),
    ] {
        let (code, out, err) = goal(&dir, &["--at", &format!("f.sw:{at}")]);
        assert_eq!(code, 0, "{at}: {out}{err}");
        assert!(out.contains(facts), "{at}: {out}");
    }
    let (_, out, _) = goal(&dir, &["--at", "f.sw:4:15", "--json"]);
    let answer: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(answer["context"]["facts"], serde_json::json!(["_: p n"]));
}

/// `goal --at` says how many hypotheses a later one of the same name hides, as
/// `check` says it of a `?` there; on a step of a proof too, and in the JSON
/// (SW-8406).
#[test]
fn goal_at_says_which_hypotheses_are_hidden() {
    let dir = folder("hidden");
    let file = "\
import Std (Nat, Option)

theorem taken (o: Option Nat) (h: o = Some 3): Nat.add 0 0 = 1 := match o with
  | None => ?
  | Some h => ?

theorem bound (n: Nat) (h: n > 0): n > 2 :=
  let h: n > 1 := ?
  ?
";
    std::fs::write(dir.join("h.sw"), file).unwrap();
    let hidden = "1 earlier hypothesis hidden by a later one of the same name";
    for (at, hides) in [
        ("4:13", false),
        ("5:15", true),
        ("8:19", false),
        ("9:3", true),
    ] {
        let (code, out, err) = goal(&dir, &["--at", &format!("h.sw:{at}")]);
        assert_eq!(code, 0, "{at}: {out}{err}");
        assert_eq!(out.contains(hidden), hides, "{at}: {out}");
        let (_, out, _) = goal(&dir, &["--at", &format!("h.sw:{at}"), "--json"]);
        let answer: Value = serde_json::from_str(&out).unwrap();
        let notes = answer["context"]["notes"].as_array().unwrap();
        assert_eq!(notes.len(), usize::from(hides), "{at}: {out}");
    }
    let (_, out, _) = goal(&dir, &["--at", "h.sw:5:5"]);
    assert!(out.contains("arm 2 of 2") && out.contains(hidden), "{out}");
}

/// A point inside a library file's `test` has an answer too, with the
/// test's own `let`s in scope: the file's tests are checked with it, as
/// `check --std` checks them (SW-8011).
#[test]
fn goal_at_inside_a_library_files_test() {
    let dir = folder("std-test");
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let line = std_line("Net/Net.sw", r#"callers.map (.heard) == ["GET /"]"#);
    let at = format!("{}:{line}", std.join("Net/Net.sw").display());
    let (code, out, err) = goal(&dir, &["--at", &at, "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    let answer: Value = serde_json::from_str(&out).unwrap();
    let declaration = answer["declaration"].as_str().unwrap_or_default();
    assert!(declaration.starts_with("test "), "{out}");
    let locals = answer["context"]["locals"].as_array().unwrap();
    assert!(locals.iter().any(|l| l["name"] == "callers"), "{out}");
}
