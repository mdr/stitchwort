//! `stitchwort audit` (SW-912, D2040; docs/research/agentic-proving.md T1
//! stage 1, T2), end to end with the built command: each verdict, the
//! allowlist from a flag and from `stitchwort.yaml`, `--strict` and
//! `--json`; and `check --counterexamples` printing the vacuity verdict
//! without `--verbose`.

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

/// A fresh folder for one test.
fn folder(name: &str) -> TempFolder {
    TempFolder::new(&format!("stitchwort-audit-{name}"))
}

/// Audits `source` as a file `a.sw`, with `args`: (exit code, stdout).
fn audit_file(name: &str, source: &str, args: &[&str]) -> (i32, String) {
    let dir = folder(name);
    std::fs::write(dir.join("a.sw"), source).unwrap();
    let mut all = vec!["audit", "a.sw"];
    all.extend(args);
    let output = stitchwort(&dir, &all);
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8(output.stdout).unwrap(),
    )
}

const CLEAN: &str = "theorem clean (n: Nat): n + 0 = n := arithmetic\n";

/// The probe of §7.2: it checks, but no input satisfies its hypothesis.
const VACUOUS: &str = "theorem vacuous (n: Nat) (h: n + 1 = 0): n = 42 := arithmetic\n";

const QUOT: &str = "def AllTrue (x: Bool) (y: Bool): Prop := Unit\n\
                    def Q: Type := Quot Bool AllTrue\n\n\
                    theorem same: (Quot.mk False: Q) = Quot.mk True := Quot.sound Trivial\n";

#[test]
fn a_clean_theorem_passes() {
    let (code, out) = audit_file("clean", CLEAN, &[]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "audited 1 theorem: 0 failed, 0 with warnings, 1 passed\n"
    );
    let (code, out) = audit_file("clean-verbose", CLEAN, &["--verbose"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "✓ clean\n    axioms: none\n    search: none in 1500 cases (sizes up to 100; evidence, \
         not a proof)\naudited 1 theorem: 0 failed, 0 with warnings, 1 passed\n"
    );
}

/// `Quot.sound` is allowed by default, and fails when the allowlist is
/// empty.
#[test]
fn an_axiom_beyond_the_allowlist_fails() {
    let (code, out) = audit_file("quot-default", QUOT, &["--no-search"]);
    assert_eq!(code, 0, "{out}");
    let (code, out) = audit_file("quot-none", QUOT, &["--allowed-axioms", ""]);
    assert_eq!(code, 1, "{out}");
    assert_eq!(
        out,
        "✗ same\n    fail: uses Quot.sound beyond the allowed axioms (none)\n\
         audited 1 theorem: 1 failed, 0 with warnings, 0 passed\n"
    );
}

#[test]
fn an_unknown_axiom_in_the_allowlist_is_an_error() {
    let dir = folder("unknown-axiom");
    std::fs::write(dir.join("a.sw"), CLEAN).unwrap();
    let output = stitchwort(&dir, &["audit", "a.sw", "--allowed-axioms", "propext"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("`propext` isn't an axiom: the axioms are Quot.sound"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// A `?` in the theorem, or in a lemma it uses.
#[test]
fn an_unfinished_theorem_fails_directly_or_through_what_it_uses() {
    let source = "theorem step (n: Nat): n = n := ?\n\n\
                  theorem uses (n: Nat): n = n := step n\n\n\
                  theorem fine (n: Nat): n = n := byComputing\n";
    let (code, out) = audit_file("unfinished", source, &["--no-search"]);
    assert_eq!(code, 1, "{out}");
    let place = "a.sw:1:33";
    assert_eq!(
        out,
        format!(
            "✗ step\n    fail: has an open goal ({place})\n\
             ✗ uses\n    fail: relies on an open goal: `step`'s ({place}); checked assuming it \
             holds\n\
             audited 3 theorems: 2 failed, 0 with warnings, 1 passed (2 rely on open goals)\n"
        )
    );
    // Named, the one that uses the lemma fails on its own.
    let (code, out) = audit_file("unfinished-named", source, &["--no-search", "uses"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.starts_with("✗ uses\n"), "{out}");
}

/// A theorem whose hypotheses held for no input warns, which doesn't fail
/// unless `--strict`.
#[test]
fn vacuous_hypotheses_warn_and_fail_only_with_strict() {
    let (code, out) = audit_file("vacuous", VACUOUS, &[]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "! vacuous\n    warn: no input made the hypotheses true (0 of 1500 cases), every one \
         rejected by hypothesis `n + 1 = 0`: if they contradict each other, the theorem is vacuous\n\
         audited 1 theorem: 0 failed, 1 with warnings, 0 passed\n"
    );
    let (code, out) = audit_file("vacuous-strict", VACUOUS, &["--strict"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.ends_with(
            "audited 1 theorem: 0 failed, 1 with warnings (--strict: warnings fail), 0 passed\n"
        ),
        "{out}"
    );
    // Without the search, there's nothing to warn about.
    let (code, out) = audit_file("vacuous-no-search", VACUOUS, &["--strict", "--no-search"]);
    assert_eq!(code, 0, "{out}");
}

/// A closed theorem that applies the warned one to arguments for all of its
/// hypotheses shows they can hold together: the warning becomes a pass.
#[test]
fn a_witness_answers_the_vacuity_warning() {
    // The hypothesis fixes `n` by its square: the search tries the numbers a
    // statement writes and their neighbours, so `n = 123456789` would hold.
    let rare = "theorem rare (n: Nat) (h: n * n = 15241578750190521): n + 0 = n := arithmetic\n";
    let (code, out) = audit_file("no-witness", rare, &["--strict"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.starts_with("! rare\n    warn: no input made the hypotheses true"),
        "{out}"
    );
    let witnessed = format!(
        "{rare}\ntheorem rareExample: 123456789 + 0 = 123456789 := rare 123456789 byComputing\n"
    );
    let (code, out) = audit_file("witness", &witnessed, &["--strict", "--verbose"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("✓ rare\n"), "{out}");
    assert!(out.contains("    witness: Main.rareExample\n"), "{out}");
    assert!(
        out.ends_with("audited 2 theorems: 0 failed, 0 with warnings, 2 passed\n"),
        "{out}"
    );
}

/// A nickname for a vacuous statement doesn't hide its binders: an alias
/// that restates `w: Claim` without applying `w` to them isn't a witness.
#[test]
fn a_nickname_does_not_hide_the_warned_theorems_binders() {
    let source = "def Claim: Prop := ∀ (n: Nat) (h: n + 1 = 0) => n = 42\n\n\
                  theorem w: Claim := n => h => arithmetic\n\n\
                  theorem alias: Claim := w\n";
    let (code, out) = audit_file("nickname", source, &["--strict"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.starts_with("! w\n"), "{out}");
    assert!(out.contains("! alias\n"), "{out}");
}

/// A theorem that only mentions the warned one, or applies it to too few
/// arguments, isn't a witness.
#[test]
fn a_theorem_that_only_mentions_the_warned_one_is_no_witness() {
    let source = "theorem rare (n: Nat) (h: n * n = 15241578750190521): n + 0 = n := arithmetic\n\n\
                  theorem usesRare (n: Nat) (h: n * n = 15241578750190521): n + 0 = n := rare n h\n";
    let (_, out) = audit_file("mention", source, &[]);
    assert!(out.starts_with("! rare\n"), "{out}");
    assert!(out.contains("! usesRare\n"), "{out}");
}

/// When every input was thrown out on the same hypothesis, the warning
/// names it.
#[test]
fn the_vacuity_warning_names_the_hypothesis_that_rejected_the_inputs() {
    let (_, out) = audit_file("names", VACUOUS, &[]);
    assert!(
        out.contains("(0 of 1500 cases), every one rejected by hypothesis `"),
        "{out}"
    );
}

/// SW-5561: where the hypothesis that rejected the inputs is about a list
/// computed from one the theorem takes, the warning says to state it for any
/// list; not where it is about the theorem's own list, or a number.
#[test]
fn the_vacuity_warning_suggests_any_list_for_a_computed_one() {
    let source = "import Std (List, Nat)\n\n\
                  theorem filtered ∀ (xs: List Nat) (h: (xs.filter (x => x > 5)).sum = 3): \
                  xs = xs := byComputing\n\n\
                  theorem own ∀ (xs: List Nat) (h: xs.sum + 1 = 0): xs = xs := byComputing\n\n\
                  theorem number ∀ (n: Nat) (h: (n + 1) * 2 = 0): n = n := byComputing\n";
    let (_, out) = audit_file("computed-list", source, &[]);
    assert_eq!(out.matches("the theorem is vacuous").count(), 3, "{out}");
    assert_eq!(out.matches("try stating it").count(), 1, "{out}");
    assert!(
        out.contains(
            "`(xs.filter (x => 5 < x)).sum = 3`: if they contradict each other, the theorem is \
             vacuous; if they don't, try stating it for any list in place of \
             `xs.filter (x => 5 < x)`, and giving it that one where you use it\n"
        ),
        "{out}"
    );
}

/// Hypotheses that are easy to meet, but not by records made apart: a claim of
/// the list, and a point inside it (SW-5245).
#[test]
fn a_member_of_a_list_of_records_is_no_vacuous_hypothesis() {
    let source = "import Std (Bool, List, Nat)\n\n\
                  type Point = { x: Nat, y: Nat }\n\
                  type Claim = { id: Nat, corner: Point, width: Nat, height: Nat }\n\n\
                  def Claim.contains (claim: Claim) (point: Point): Bool :=\n  \
                  claim.corner.x ≤ point.x && point.x < claim.corner.x + claim.width\n    \
                  && claim.corner.y ≤ point.y && point.y < claim.corner.y + claim.height\n\n\
                  theorem inside ∀ (claims: List Claim) (claim: Claim) (member: claim ∈ claims)\n    \
                  (point: Point) (inClaim: claim.contains point = True): 0 < claim.width :=\n  \
                  arithmetic\n";
    let (code, out) = audit_file("member", source, &["--strict"]);
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("no input made the hypotheses true"), "{out}");
}

/// A theorem that concludes `Void`, or a `Not`, claims its hypotheses
/// contradict each other: their never holding is no warning.
#[test]
fn a_theorem_concluding_void_doesnt_warn() {
    let source = "theorem impossible (n: Nat) (h: n + 1 = 0): Void := arithmetic\n\n\
                  theorem notZero (n: Nat): Not (n + 1 = 0) := h => arithmetic\n";
    let (code, out) = audit_file("refutes", source, &["--strict", "--verbose"]);
    assert_eq!(code, 0, "{out}");
    let line = "    search: gave up: the hypotheses held in 0 of 1500 cases (as it claims: it \
                concludes that they contradict each other)\n";
    assert_eq!(
        out,
        format!(
            "✓ impossible\n    axioms: none\n{line}✓ notZero\n    axioms: none\n{line}\
             audited 2 theorems: 0 failed, 0 with warnings, 2 passed\n"
        )
    );
}

/// SW-9027: a parameter of a type with no values, beside one whose random
/// inputs go on after the small ones are all made (a `Text`): none can be
/// made, which ended the audit with an internal error.
#[test]
fn a_parameter_of_a_type_with_no_values_is_not_searched() {
    let source = "type Never: Type\n\n\
                  theorem anything ∀ (text: Text) (x: Never): text = \"\" := match x with | ()\n";
    let (code, out) = audit_file("no-values", source, &["--strict"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.ends_with(
            "0 failed, 0 with warnings, 1 passed (1 not searched: `--verbose` names it)\n"
        ),
        "{out}"
    );
    let (_, out) = audit_file("no-values-verbose", source, &["--verbose"]);
    assert!(
        out.contains("search: inconclusive (no input was tried)"),
        "{out}"
    );
}

/// SW-9029: the summary says how many of the theorems passed without being
/// searched, and nothing where the search wasn't asked for.
#[test]
fn the_summary_counts_the_theorems_not_searched() {
    let source = format!(
        "{CLEAN}\ntheorem allSmall ∀ (m: Nat) (h: ∀ (n: Nat) => n < 5): m = 7 :=\n  \
         let bad := h 5\n  arithmetic\n\n\
         theorem same ∀ (f: Nat → Nat): f 0 = f 0 := byComputing\n"
    );
    let summary = "audited 3 theorems: 0 failed, 0 with warnings, 3 passed";
    let (code, out) = audit_file("unsearched", &source, &["--strict"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        format!("{summary} (2 not searched: `--verbose` names them)\n")
    );
    let (_, out) = audit_file("unsearched-no-search", &source, &["--no-search"]);
    assert_eq!(out, format!("{summary}\n"));
    let (_, out) = audit_file("unsearched-json", &source, &["--json"]);
    let json: serde_json::Value = serde_json::from_str(&out).expect("one JSON object");
    assert_eq!(json["summary"]["unsearched"], 2, "{out}");
    assert_eq!(json["summary"]["passed"], 3, "{out}");
}

/// SW-9028: "every result of `f x` is good", of an `f` that gave no result
/// for any input. Each case is described in the file.
#[test]
fn a_spec_of_a_computation_that_gives_no_result_warns() {
    let source = include_str!("audit/never-answers.sw");
    let warned = |out: &str| -> Vec<String> {
        (out.lines())
            .filter_map(|l| l.strip_prefix("! ").map(str::to_string))
            .collect()
    };
    let (code, out) = audit_file("never-answers", source, &["--verbose"]);
    assert_eq!(code, 0, "{out}");
    let expected = [
        "neverSpec",
        "eitherSpec",
        "smallOfLarge",
        "closedSpec",
        "asksSpec",
    ];
    assert_eq!(warned(&out), expected, "{out}");
    // These all checked: none has a counterexample (SW-9037).
    assert!(!out.contains("counterexample"), "{out}");
    assert!(
        out.contains("✓ smallSpec\n    axioms: none\n    search: none in"),
        "{out}"
    );
    assert!(
        out.contains(
            "! neverSpec\n    warn: no input made `never text` give a result (0 of 1500 cases): \
             if it never gives one, the theorem is vacuous\n"
        ),
        "{out}"
    );
    assert!(
        out.contains("`closed` give a result (0 of 1 case)"),
        "{out}"
    );
    assert!(out.contains("    witness: Main.rareExample\n"), "{out}");
    // The warning fails with `--strict`, as the others do, and is what
    // `rareSpec` gets without its witness.
    let end = source.find("theorem rareExample").expect("the witness");
    let (code, out) = audit_file("never-answers-strict", &source[..end], &["--strict"]);
    assert_eq!(code, 1, "{out}");
    assert_eq!(warned(&out).last().map(String::as_str), Some("rareSpec"));
}

#[test]
fn json_gives_every_theorem_and_its_findings() {
    let source = format!("{CLEAN}\n{VACUOUS}\n{QUOT}");
    let (code, out) = audit_file("json", &source, &["--json", "--allowed-axioms", ""]);
    assert_eq!(code, 1, "{out}");
    let json: serde_json::Value = serde_json::from_str(&out).expect("one JSON object");
    assert_eq!(json["version"], 2);
    assert_eq!(json["ok"], false);
    assert_eq!(json["allowed_axioms"], serde_json::json!([]));
    assert_eq!(
        json["summary"],
        serde_json::json!({
            "theorems": 3,
            "generated": 0,
            "failed": 1,
            "warned": 1,
            "passed": 1,
            "assuming": 0,
            "unfinished": 0,
            "unsearched": 0,
            "errors": 0
        })
    );
    let theorems = json["theorems"].as_array().unwrap();
    let names: Vec<&str> = theorems
        .iter()
        .map(|t| t["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["clean", "vacuous", "same"]);
    assert_eq!(theorems[0]["findings"], serde_json::json!([]));
    assert_eq!(theorems[0]["search"]["verdict"], "none-found");
    assert_eq!(theorems[1]["findings"][0]["check"], "vacuous");
    assert_eq!(theorems[1]["findings"][0]["severity"], "warn");
    assert_eq!(theorems[1]["search"]["verdict"], "never-held");
    assert_eq!(theorems[1]["search"]["held"], 0);
    assert_eq!(theorems[2]["axioms"], serde_json::json!(["Quot.sound"]));
    assert_eq!(theorems[2]["findings"][0]["check"], "axioms");
    assert_eq!(theorems[2]["findings"][0]["severity"], "fail");
    assert_eq!(theorems[2]["status"], "checked");
    assert_eq!(theorems[2]["openGoals"], serde_json::json!([]));
}

/// A theorem that relies on an open goal is `assuming`, and names the goal;
/// one that can't be checked until a goal is filled is `unfinished`, and
/// names it too (D3505).
#[test]
fn json_names_the_goals_a_theorem_relies_on_or_waits_for() {
    let source = "def two: Nat := ?\n\n\
                  theorem step (n: Nat): n = n := ?\n\n\
                  theorem uses (n: Nat): n = n := step n\n\n\
                  theorem blocked: two = 3 := byComputing\n";
    let (code, out) = audit_file("json-goals", source, &["--json", "--no-search"]);
    assert_eq!(code, 1, "{out}");
    let json: serde_json::Value = serde_json::from_str(&out).expect("one JSON object");
    let by_name = |name: &str| {
        json["theorems"]
            .as_array()
            .unwrap()
            .iter()
            .find(|t| t["name"] == name)
            .unwrap_or_else(|| panic!("{name} in {out}"))
            .clone()
    };
    let uses = by_name("uses");
    assert_eq!(uses["status"], "assuming");
    assert_eq!(uses["findings"][0]["check"], "unfinished");
    assert_eq!(uses["openGoals"][0]["declaration"], "Main.step");
    assert_eq!(uses["openGoals"][0]["line"], 3);
    let blocked = by_name("blocked");
    assert_eq!(blocked["status"], "unfinished");
    assert_eq!(blocked["openGoals"][0]["declaration"], "Main.two");
    assert!(
        (blocked["findings"][0]["message"].as_str().unwrap()).contains("can't be checked until"),
        "{out}"
    );
    assert_eq!(json["summary"]["assuming"], 2);
    assert_eq!(json["summary"]["unfinished"], 1);
}

/// Generated declarations are counted apart from the theorems written in
/// source: a record's `T.ext`, and a variant's shared-field update lemmas.
#[test]
fn generated_lemmas_are_counted_apart_from_written_theorems() {
    let source = "type Grade = { letter: Nat, modifier: Nat }\n\n\
                  type Change =\n  | Set (letter: Nat) (modifier: Nat)\n  | Keep (letter: Nat) (modifier: Nat)\n\n\
                  theorem gradeRefl (g: Grade): g = g := byComputing\n";
    let (code, out) = audit_file("generated", source, &["--no-search"]);
    assert_eq!(code, 0, "{out}");
    // The record's `Grade.ext`, and Change's four update lemmas.
    assert_eq!(
        out,
        "audited 1 theorem and 5 generated lemmas: 0 failed, 0 with warnings, 6 passed\n"
    );
}

/// A generated declaration's failure is counted too, not printed as
/// `0 failed`: these equations inherit `Quot.sound` from the definition
/// they unfold.
#[test]
fn a_failing_generated_declaration_is_counted_and_fails() {
    let source = "def AllTrue (x: Bool) (y: Bool): Prop := Unit\n\
                  def Q: Type := Quot Bool AllTrue\n\n\
                  def q (n: Nat): Nat :=\n  let e: (Quot.mk False: Q) = Quot.mk True := Quot.sound Trivial\n  n\n\n\
                  def f: Nat → Nat\n  | 0 => q 0\n  | Succ k => q k\n\n\
                  theorem clean (n: Nat): n = n := byComputing\n";
    let (code, out) = audit_file(
        "generated-fail",
        source,
        &["--no-search", "--allowed-axioms", ""],
    );
    assert_eq!(code, 1, "{out}");
    let fail = "    fail: uses Quot.sound beyond the allowed axioms (none)\n";
    assert_eq!(
        out,
        format!(
            "✗ f.eq1\n{fail}✗ f.eq2\n{fail}\
             audited 1 theorem and 2 generated lemmas: 2 failed, 0 with warnings, 1 passed\n"
        )
    );
}

/// A generated record's `T.ext` lemma is marked `generated` in the JSON, and
/// its vacuity warning is suppressed: the compiler wrote its hypotheses, so
/// a random miss says nothing (SW-2765; SW-2760's (c) policy).
#[test]
fn a_generated_ext_lemma_is_marked_generated_and_not_warned_about() {
    // A record big enough that the enumerated inputs don't reach it (a `W3`
    // has size 4 at least, so two records have 106, and the enumeration
    // stops at 100), and with a `Char` so the random phase runs: its two
    // records are drawn separately, so the hypotheses never hold.
    let source = "type W0 = | Mk0 (n: Nat)\n\
                  type W1 = | Mk1 (w: W0)\n\
                  type W2 = | Mk2 (w: W1)\n\
                  type W3 = | Mk3 (w: W2)\n\n\
                  type R = { w0: W3, w1: W3, w2: W3, w3: W3, w4: W3, w5: W3, w6: W3, \
                  w7: W3, w8: W3, w9: W3, w10: W3, w11: W3, w12: W3, c0: Char, c1: Char }\n\n\
                  theorem refl (x: R): x = x := byComputing\n";
    let (code, out) = audit_file("generated-ext", source, &["--json"]);
    assert_eq!(code, 0, "{out}");
    let json: serde_json::Value = serde_json::from_str(&out).expect("one JSON object");
    let ext = json["theorems"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "R.ext")
        .expect("the generated ext lemma");
    assert_eq!(ext["generated"], true, "{out}");
    assert_eq!(ext["search"]["verdict"], "never-held", "{out}");
    assert!(
        !ext["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["check"] == "vacuous"),
        "{out}"
    );
}

/// In a project: a namespace, a theorem by its full name, and the
/// allowlist from `stitchwort.yaml`.
#[test]
fn a_project_audits_namespaces_and_names_with_its_own_allowlist() {
    let dir = folder("project");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("stitchwort.yaml"),
        "audit:\n  allowed-axioms: []\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        format!("namespace Proof\n\n{CLEAN}\n{QUOT}"),
    )
    .unwrap();
    std::fs::write(
        dir.join("src/b.sw"),
        format!("namespace Other\n\n{VACUOUS}"),
    )
    .unwrap();
    let everything = stitchwort(&dir, &["audit", "--no-search"]);
    let named = stitchwort(&dir, &["audit", "--no-search", "Proof.clean"]);
    let namespace = stitchwort(&dir, &["audit", "Other"]);
    let flag = stitchwort(
        &dir,
        &["audit", "--no-search", "--allowed-axioms", "Quot.sound"],
    );
    std::fs::write(
        dir.join("stitchwort.yaml"),
        "audit:\n  allowed-axioms: [propext]\n",
    )
    .unwrap();
    let bad_config = stitchwort(&dir, &["audit"]);
    let stdout = |o: &Output| String::from_utf8_lossy(&o.stdout).to_string();
    assert_eq!(everything.status.code(), Some(1), "{}", stdout(&everything));
    assert_eq!(
        stdout(&everything),
        "✗ Proof.same\n    fail: uses Quot.sound beyond the allowed axioms (none)\n\
         audited 3 theorems: 1 failed, 0 with warnings, 2 passed\n"
    );
    assert_eq!(named.status.code(), Some(0));
    assert_eq!(
        stdout(&named),
        "audited 1 theorem: 0 failed, 0 with warnings, 1 passed\n"
    );
    assert_eq!(namespace.status.code(), Some(0));
    assert!(
        stdout(&namespace).starts_with("! Other.vacuous\n"),
        "{}",
        stdout(&namespace)
    );
    assert_eq!(flag.status.code(), Some(0), "{}", stdout(&flag));
    assert_eq!(bad_config.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad_config.stderr)
            .contains("lists `propext`, which isn't an axiom"),
        "{}",
        String::from_utf8_lossy(&bad_config.stderr)
    );
}

/// `audit FILE` on a source file of a project audits it in the project
/// (SW-6248): its `import Lib (..)` resolves, instead of every theorem
/// waiting for an import that failed. Names after the file are the
/// theorems as written in it.
#[test]
fn audit_of_a_project_file_resolves_the_projects_imports() {
    let dir = folder("project-file");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/lib.sw"),
        "namespace Lib\n\ndef two: Nat := 2\n\ntheorem twoIsTwo: two = 2 := byComputing\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/use.sw"),
        "namespace Use\n\nimport Lib (..)\n\ntheorem usesLib: two = 2 := twoIsTwo\n\n\
         theorem other: two + 0 = 2 := byComputing\n",
    )
    .unwrap();
    let whole = stitchwort(&dir, &["audit", "src/use.sw"]);
    let named = stitchwort(&dir, &["audit", "src/use.sw", "usesLib"]);
    let stdout = |o: &Output| String::from_utf8_lossy(&o.stdout).to_string();
    assert_eq!(whole.status.code(), Some(0), "{}", stdout(&whole));
    assert_eq!(
        stdout(&whole),
        "audited 2 theorems: 0 failed, 0 with warnings, 2 passed\n"
    );
    assert_eq!(named.status.code(), Some(0), "{}", stdout(&named));
    assert_eq!(
        stdout(&named),
        "audited 1 theorem: 0 failed, 0 with warnings, 1 passed\n"
    );
}

/// A lane runs `audit:touched` over the namespaces it touched, and some
/// (an AoC day's program namespace, say) have no theorems: that is a note,
/// not a failure. A namespace the project doesn't have is still an error.
#[test]
fn a_namespace_with_no_theorems_is_noted_but_not_an_error() {
    let dir = folder("empty-namespace");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    std::fs::write(dir.join("src/a.sw"), "namespace Bare\n\ndef x: Nat := 1\n").unwrap();
    std::fs::write(dir.join("src/b.sw"), format!("namespace Other\n\n{CLEAN}")).unwrap();
    let empty = stitchwort(&dir, &["audit", "--no-search", "Bare"]);
    let mixed = stitchwort(&dir, &["audit", "--no-search", "Bare", "Other"]);
    let unknown = stitchwort(&dir, &["audit", "--no-search", "Nope"]);
    assert_eq!(
        empty.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&empty.stderr)
    );
    assert!(
        String::from_utf8_lossy(&empty.stderr).contains("no theorems in `Bare`"),
        "{}",
        String::from_utf8_lossy(&empty.stderr)
    );
    assert_eq!(
        mixed.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&mixed.stderr)
    );
    assert!(
        String::from_utf8_lossy(&mixed.stderr).contains("no theorems in `Bare`"),
        "{}",
        String::from_utf8_lossy(&mixed.stderr)
    );
    assert!(
        String::from_utf8_lossy(&mixed.stdout)
            .contains("audited 1 theorem: 0 failed, 0 with warnings, 1 passed"),
        "{}",
        String::from_utf8_lossy(&mixed.stdout)
    );
    assert_eq!(unknown.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&unknown.stderr);
    assert!(stderr.contains("E-NAMESPACE-UNKNOWN"), "{stderr}");
    assert!(stderr.contains("there's no namespace `Nope`"), "{stderr}");
}

#[test]
fn an_unknown_theorem_is_an_error() {
    let dir = folder("unknown-theorem");
    std::fs::write(dir.join("a.sw"), CLEAN).unwrap();
    let output = stitchwort(&dir, &["audit", "a.sw", "nope"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stderr).contains("there's no theorem `nope`"));
}

/// A name that the library doesn't have, alone, beside one it has, or several
/// in one argument, is an error, and found without loading the whole library:
/// it was "audited 0 theorems", a pass (SW-9333). A namespace of it that has no
/// theorems is still only noted.
#[test]
fn a_name_the_library_does_not_have_is_an_error() {
    let dir = folder("unknown-library-name");
    let good = "Std.Bool.orOfNotTrue";
    let joined = "Std.Bool.orOfNotTrue Std.Bool.andTrue";
    for (names, missing, note) in [
        (&["Std.Bool.orOfNotTru"][..], "Std.Bool.orOfNotTru", good),
        (
            &[good, "Std.Bool.orOfNotTru"],
            "Std.Bool.orOfNotTru",
            "did you mean",
        ),
        (&["Std.Nope.nothing"], "Std.Nope.nothing", ""),
        // Which takes minutes for a name that is there.
        (&["--coverage", "Std.Bool", "Std.Nope"], "Std.Nope", ""),
        (
            &[joined],
            joined,
            "give each name as an argument of its own",
        ),
    ] {
        let args: Vec<&str> = ["audit"].iter().chain(names).copied().collect();
        let output = stitchwort(&dir, &args);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{names:?}: {err}");
        let said = format!("error: there's no `{missing}` in the standard library");
        assert!(
            err.contains(&said) && err.contains(note),
            "{names:?}: {err}"
        );
        assert!(output.stdout.is_empty(), "{names:?}: {output:?}");
    }
}

/// A misspelt theorem of a project or a file is told the nearest one.
#[test]
fn a_misspelt_theorem_is_told_the_nearest() {
    let dir = folder("misspelt-theorem");
    std::fs::write(dir.join("a.sw"), CLEAN).unwrap();
    let output = stitchwort(&dir, &["audit", "a.sw", "cleann"]);
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{err}");
    assert!(err.contains("did you mean `clean`?"), "{err}");
}

/// T2: `check --counterexamples` prints a theorem that checked though no
/// input made its hypotheses true, without `--verbose`, and counts it
/// apart; it still succeeds.
#[test]
fn check_counterexamples_prints_never_held_hypotheses_without_verbose() {
    let dir = folder("check");
    std::fs::write(dir.join("a.sw"), format!("{CLEAN}\n{VACUOUS}")).unwrap();
    let output = stitchwort(&dir, &["check", "a.sw", "--counterexamples"]);
    assert!(output.status.success());
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "  ! vacuous  gave up: the hypotheses held in 0 of 10000 cases (if they contradict each \
         other, the theorem is vacuous)\n"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains(
            "searched 2 theorems for counterexamples: 0 false, 1 with none found, 1 gave up (1 \
             with the hypotheses true in no case), 0 inconclusive, 0 not applicable"
        ),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// SW-1525: a statement naming a computation too big to read back in normal
/// form is out of scope for the search, not a hang.
#[test]
fn a_statement_naming_a_huge_computation_skips_its_search() {
    let source = "def countdown (acc: Nat): Nat → Nat\n  | 0 => acc\n  | Succ k => countdown (acc + 1) k\n\n\
                  def Big (n: Nat): Prop := n = n\n\n\
                  theorem big (m: Nat): Big (countdown 0 100000000) := byComputing\n";
    let (code, out) = audit_file("huge", source, &["--verbose"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("search: not applicable: reading the statement back took more than"),
        "{out}"
    );
    assert!(
        out.ends_with(
            "audited 1 theorem and 3 generated lemmas: 0 failed, 0 with warnings, 4 passed \
             (1 not searched)\n"
        ),
        "{out}"
    );
}

/// SW-2943 (docs/proposals/tests-with-errors.md §4.5): `A` has an error and
/// a false theorem, and a theorem that waits for the error; `B` is fine.
const ERRORS_IN_A: &str = r#"namespace A

def double (n: Nat): Nat := n + n

def broken (n: Nat): Nat := "oops"

def twice (n: Nat): Nat := broken n + 1

theorem doubleTwo: double 2 = 5 := byComputing

theorem twiceOne: twice 1 = 2 := byComputing
"#;

const B_USES_A: &str = r#"namespace B

import A (double)

theorem quadOne: double 2 = 4 := byComputing
"#;

fn project_with_errors(name: &str) -> TempFolder {
    let dir = folder(name);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/a.sw"), ERRORS_IN_A).unwrap();
    std::fs::write(dir.join("src/b.sw"), B_USES_A).unwrap();
    dir
}

/// The verdicts are printed even though the project has errors, each
/// theorem by what is wrong with it; the one that doesn't touch an error
/// passes, and the run still fails (§4.8).
#[test]
fn audit_gives_a_verdict_per_theorem_in_a_project_with_errors() {
    let dir = project_with_errors("errors");
    let output = stitchwort(&dir, &["audit", "--no-search"]);
    // Places start with the project folder's name.
    let folder = format!("{}/", dir.file_name().unwrap().to_string_lossy());
    let stdout = String::from_utf8(output.stdout)
        .unwrap()
        .replace(&folder, "");
    assert_eq!(output.status.code(), Some(1), "{stdout}");
    assert_eq!(
        stdout,
        "✗ A.doubleTwo\n    fail: has an error (src/a.sw:9:36)\n\
         ✗ A.twiceOne\n    fail: can't be checked until `broken` is fixed (src/a.sw:5:29)\n\
         audited 3 theorems: 2 failed, 0 with warnings, 1 passed (2 errors in the project)\n"
    );
}

#[test]
fn audit_json_has_a_status_for_a_theorem_with_an_error_or_waiting_for_one() {
    let dir = project_with_errors("errors-json");
    let output = stitchwort(&dir, &["audit", "--no-search", "--json"]);
    assert_eq!(output.status.code(), Some(1));
    let v: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(v["ok"], false);
    assert_eq!(v["summary"]["errors"], 2);
    let rows: Vec<_> = (v["theorems"].as_array().unwrap().iter())
        .map(|t| {
            (
                t["name"].as_str().unwrap(),
                t["status"].as_str().unwrap(),
                t["error"]["declaration"].as_str(),
                t["error"]["line"].as_u64(),
            )
        })
        .collect();
    assert_eq!(
        rows,
        [
            ("A.doubleTwo", "failed", Some("A.doubleTwo"), Some(9)),
            ("A.twiceOne", "waiting", Some("broken"), Some(5)),
            ("B.quadOne", "checked", None, None),
        ]
    );
    assert_eq!(v["theorems"][1]["findings"][0]["check"], "waiting");
}

/// A theorem that passes doesn't make a project with errors succeed.
#[test]
fn audit_fails_for_an_error_elsewhere_even_if_every_theorem_passes() {
    let dir = project_with_errors("errors-elsewhere");
    let output = stitchwort(&dir, &["audit", "--no-search", "B"]);
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(1), "{stdout}");
    assert!(
        stdout.ends_with("1 passed (2 errors in the project)\n"),
        "{stdout}"
    );
}

/// A failed import leaves declarations that wait, none with an error of
/// their own to count; the audit still fails, for a file and a project.
#[test]
fn an_audit_with_a_failed_import_does_not_exit_0() {
    let source = "namespace A\n\nimport Missing (..)\n\ndef f: Nat := helper 1\n\n\
                  theorem clean (n: Nat): n + 0 = n := arithmetic\n";
    let (code, out) = audit_file("failed-import", source, &["--json"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains("\"ok\":false") || out.contains("\"ok\": false"),
        "{out}"
    );
    let dir = folder("failed-import-project");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/a.sw"), source).unwrap();
    let output = stitchwort(&dir, &["audit", "--json"]);
    let out = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(1), "{out}");
    assert!(
        out.contains("\"ok\":false") || out.contains("\"ok\": false"),
        "{out}"
    );
}

/// A project with a definition of each kind of coverage (SW-5447): `double`
/// has a theorem about it, `triple` only an example, `quad` only a test
/// (and a theorem whose proof, not statement, uses `lonely`).
fn coverage_project(name: &str) -> TempFolder {
    let dir = folder(name);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace Cov\n\n\
         def double (n: Nat): Nat := n + n\n\n\
         def triple (n: Nat): Nat := n + n + n\n\n\
         def quad (n: Nat): Nat := double (double n)\n\n\
         def lonely (n: Nat): Nat := n + 7\n\n\
         theorem doubleAdd (n: Nat): double n = n + n := byComputing\n\n\
         theorem tripleExample: triple 1 = 3 := byComputing\n\n\
         theorem usesLonely (n: Nat): n + n = n + n := by\n  \
         have h: lonely n = n + 7 := byComputing\n  \
         byComputing\n\n\
         test \"quad\" := quad 1 == 4\n",
    )
    .unwrap();
    dir
}

#[test]
fn coverage_lists_untouched_first_with_counts() {
    let dir = coverage_project("coverage-text");
    let output = stitchwort(&dir, &["audit", "--coverage", "Cov"]);
    let out = String::from_utf8(output.stdout).unwrap().replace(
        &format!("{}/", dir.file_name().unwrap().to_str().unwrap()),
        "",
    );
    assert_eq!(output.status.code(), Some(0), "{out}");
    assert_eq!(
        out,
        "untouched Cov.lonely (src/a.sw:9)\n\
         tested    Cov.triple (src/a.sw:5)\n\
         tested    Cov.quad (src/a.sw:7)\n\
         proved    Cov.double (src/a.sw:3)\n\n\
         Cov: 1 proved, 2 tested, 1 untouched\n\
         total: 1 proved, 2 tested, 1 untouched\n"
    );
}

#[test]
fn coverage_json_has_the_counts_and_each_definition() {
    let dir = coverage_project("coverage-json");
    let output = stitchwort(&dir, &["audit", "--coverage", "--json"]);
    let out = String::from_utf8(output.stdout).unwrap().replace(
        &format!("{}/", dir.file_name().unwrap().to_str().unwrap()),
        "",
    );
    assert_eq!(
        out,
        "{\"definitions\":[\
         {\"file\":\"src/a.sw\",\"level\":\"untouched\",\"line\":9,\"name\":\"Cov.lonely\"},\
         {\"file\":\"src/a.sw\",\"level\":\"tested\",\"line\":5,\"name\":\"Cov.triple\"},\
         {\"file\":\"src/a.sw\",\"level\":\"tested\",\"line\":7,\"name\":\"Cov.quad\"},\
         {\"file\":\"src/a.sw\",\"level\":\"proved\",\"line\":3,\"name\":\"Cov.double\"}],\
         \"namespaces\":[{\"namespace\":\"Cov\",\"proved\":1,\"tested\":2,\"untouched\":1}],\
         \"ok\":true,\
         \"total\":{\"namespace\":\"total\",\"proved\":1,\"tested\":2,\"untouched\":1},\
         \"version\":1}\n"
    );
}

/// A program's own `Nat` prints like `Std.Nat`, so the search's plans for
/// the two must not be shared: the derived enumeration lemmas take a
/// `Std.Nat` besides the program's `Nat` (SW-7021; the fuzzer's void attempt
/// 540 panicked in the runtime).
#[test]
fn a_type_named_nat_audits_without_a_panic() {
    let (code, out) = audit_file("own-nat", "type Nat: Type =\n  | Choose\n", &[]);
    assert_eq!(code, 0, "{out}");
}

/// `List Nat` of the program's own `Nat` and `List Std.Nat` print alike, so
/// the search's input plans, keyed by the printed type, shared one and gave
/// `ys` the program's constructors (SW-7026).
#[test]
fn a_list_of_a_type_named_nat_is_not_a_list_of_std_nat() {
    let source = "type Nat: Type =\n  | Choose\n\n\
                  def total (xs: Std.List Nat) (ys: Std.List Std.Nat): Std.Nat := Std.List.length ys\n\n\
                  theorem v (xs: Std.List Nat) (ys: Std.List Std.Nat) (h: Std.List.length ys = 7): \
                  total xs ys = 8 := arithmetic\n";
    let dir = folder("own-nat-list");
    std::fs::write(dir.join("a.sw"), source).unwrap();
    let output = stitchwort(&dir, &["audit", "a.sw"]);
    // The counterexample is in the diagnostic, on stderr.
    let out = String::from_utf8(output.stderr).unwrap();
    assert!(out.contains("ys = [0, 0, 0, 0, 0, 0, 0]"), "{out}");
}

// What `main` trusts beyond the kernel (SW-7606).

/// A program that prints, reads the clock and a file, and adds. A handler's
/// clause counts only for an operation the program names, so of the clock's
/// three and the disk's four operations two are listed.
const TOUCHES: &str = "import Std (Clock, Files, Instant)\n\n\
    def main(): {IO} () :=\n  \
    let now := Clock.real (() => Clock.now ())\n  \
    let found := Files.onDisk (() => Files.read \"a.txt\".toPath)\n  \
    IO.print \"${now.toMicros + 1} ${found.isOk}\"\n";

#[test]
fn a_program_s_operations_and_natives_are_named_in_short() {
    let (code, out) = audit_file("trust", TOUCHES, &[]);
    assert_eq!(code, 0, "{out}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        lines[0],
        "What `main` trusts beyond the kernel (each explained by `--trust`):"
    );
    assert_eq!(lines[1], "  outside itself, it can do 3 things:");
    assert_eq!(lines[2], "    IO.print, clock.now, file.read");
    assert!(
        lines[3].ends_with(" definitions run as the runtime's own code, not as written:"),
        "{out}"
    );
    assert!(out.contains("Int.add"), "{out}");
    assert!(lines.iter().all(|line| line.len() <= 100), "{out}");
    assert_eq!(
        lines.last().copied(),
        Some("audited 0 theorems: 0 failed, 0 with warnings, 0 passed")
    );
}

#[test]
fn trust_explains_each_operation_and_native() {
    let (code, out) = audit_file("trust-detail", TOUCHES, &["--trust"]);
    assert_eq!(code, 0, "{out}");
    let squeezed: Vec<String> = (out.lines())
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    for line in [
        "IO.print writes a line to standard output (in `main`)",
        "clock.now reads the date and time (in `Clock.real`)",
        "file.read reads a file (in `Files.onDisk`)",
        "arithmetic on whole numbers",
    ] {
        assert!(
            squeezed.iter().any(|l| l == line),
            "no line {line:?} in:\n{out}"
        );
    }
    // Each native is named by the definition it stands for, with its place.
    assert!(
        out.lines()
            .any(|l| l.trim_start().starts_with("Int.add ") && l.contains(".sw:")),
        "{out}"
    );
    // What the program doesn't reach isn't listed.
    assert!(
        !out.contains("net.listen") && !out.contains("env.get"),
        "{out}"
    );
}

/// What the short report says `source`'s `main` can do outside itself.
fn can_do(name: &str, source: &str) -> String {
    let (code, out) = audit_file(name, source, &[]);
    assert_eq!(code, 0, "{out}");
    let lines: Vec<&str> = out.lines().collect();
    let at = (lines.iter())
        .position(|l| l.contains("outside itself"))
        .unwrap_or_else(|| panic!("{out}"));
    let until = (lines.iter())
        .position(|l| l.contains("run as the runtime's own code"))
        .unwrap_or_else(|| panic!("{out}"));
    (lines[at + 1..until].iter())
        .map(|l| l.trim())
        .collect::<Vec<_>>()
        .join(" ")
}

/// A handler's clause is counted only for an operation the program names
/// (SW-7826): the network's and the disk's handlers have a clause for
/// every operation, and these programs use one or two.
#[test]
fn a_handler_counts_only_for_the_operations_the_program_names() {
    let listens = "import Std (Net)\n\n\
        def main(): {IO} () :=\n  \
        let heard := Net.real (() =>\n    \
        match Net.listen (Net.Interface.Loopback, 8080) with\n      \
        | Ok listener =>\n        \
        let _ := Net.stopListening listener.listener\n        \
        \"listening\"\n      \
        | Err _ => \"not listening\")\n  \
        IO.print heard\n";
    assert_eq!(
        can_do("trust-listens", listens),
        "IO.print, net.listen, net.stopListening"
    );
    let reads = "import Std (Files)\n\n\
        def never(): {Files} Bool := (Files.write (\"a.txt\".toPath, \"x\")).isOk\n\n\
        def main(): {IO} () :=\n  \
        let found := Files.onDisk (() => Files.read \"a.txt\".toPath)\n  \
        IO.print \"${found.isOk}\"\n";
    // `never` performs a write, and nothing reaches it.
    assert_eq!(can_do("trust-reads", reads), "IO.print, file.read");
}

/// It never lists too little: an operation performed only by another
/// handler's clause is found once the program names what that clause is
/// for, and an operation kept as a value counts though nothing calls it.
#[test]
fn an_operation_reached_through_a_handler_or_kept_as_a_value_is_listed() {
    let notes = |body: &str| {
        format!(
            "import Std (Files)\n\n\
             ability Notes where\n  \
             keep: Text → {{Notes}} Nat\n  \
             count: () → {{Notes}} Nat\n\n\
             def Notes.onDisk (prog: () → {{Notes, Files | e}} a): {{Files | e}} a :=\n  \
             handle prog() with\n    \
             | return x => x\n    \
             | Notes.keep line, resume =>\n      \
             let _ := Files.write (\"notes.txt\".toPath, line)\n      \
             resume 1\n    \
             | Notes.count _, resume =>\n      \
             resume\n        \
             (match Files.list \".\".toPath with\n          \
             | Ok entries => entries.length\n          \
             | Err _ => 0)\n\n\
             def main(): {{IO}} () :=\n  \
             let said := Files.onDisk (() => Notes.onDisk (() => {body}))\n  \
             IO.print \"${{said}}\"\n"
        )
    };
    // The disk is written only by the clause for `keep`, and listed only by
    // the clause for `count`.
    assert_eq!(
        can_do("trust-keeps", &notes("Notes.keep \"one\"")),
        "IO.print, file.write"
    );
    assert_eq!(
        can_do("trust-counts", &notes("Notes.count ()")),
        "IO.print, file.list"
    );
    let record = "import Std (Files, FileError, Path)\n\n\
        type Tools = { save: (Path, Text) → {Files} Result () FileError }\n\n\
        def tools: Tools := { save = Files.write }\n\n\
        def later (kit: Tools) (wanted: Bool): {Files} Bool :=\n  \
        if wanted then (kit.save (\"a.txt\".toPath, \"x\")).isOk else False\n\n\
        def main(): {IO} () :=\n  \
        let done := Files.onDisk (() => later tools False)\n  \
        IO.print \"${done}\"\n";
    assert_eq!(can_do("trust-record", record), "IO.print, file.write");
    // A handler handed its work as a function: the function counts whether
    // or not the clause that calls it can run.
    let handed = "import Std (Files, FileError, Path)\n\n\
        ability Notes where\n  \
        keep: Text → {Notes} ()\n\n\
        def Notes.with (save: Text → {Files | e} ()) (prog: () → {Notes, Files | e} a): {Files | e} a :=\n  \
        handle prog() with\n    \
        | return x => x\n    \
        | Notes.keep line, resume => resume (save line)\n\n\
        def onDisk (line: Text): {Files} () :=\n  \
        let _ := Files.write (\"notes.txt\".toPath, line)\n  \
        ()\n\n\
        def main(): {IO} () := Files.onDisk (() => Notes.with onDisk (() => ()))\n";
    assert_eq!(can_do("trust-handed", handed), "file.write");
}

/// A host call counts for the name written at the call. A definition that
/// holds one operation's name and calls the host with a name it is given
/// was listed with the one it holds and nothing said (SW-8107): it is now
/// named as calling whatever its name turns out to be.
#[test]
fn a_host_call_with_a_name_it_is_given_is_said_to_reach_anything() {
    let source = "import Std (Host)\n\n\
        def ask (name: Text) (quiet: Bool): {IO} Host.Wire :=\n  \
        IO.host (if quiet then \"clock.now\" else name, Host.Wire.Absent)\n\n\
        def main(): {IO} () :=\n  \
        let _ := ask \"file.write\" False\n  \
        ()\n";
    let (code, out) = audit_file("trust-given-name", source, &[]);
    assert_eq!(code, 0, "{out}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[1], "  outside itself, it can do 1 thing:", "{out}");
    assert_eq!(lines[2], "    clock.now", "{out}");
    assert_eq!(
        lines[3], "  and whatever host operation these name when they run:",
        "{out}"
    );
    assert_eq!(lines[4], "    ask", "{out}");
    let (_, out) = audit_file("trust-given-name-detail", source, &["--trust"]);
    assert!(
        out.contains("what they reach can't be listed: ask\n"),
        "{out}"
    );
}

#[test]
fn a_program_that_touches_nothing_says_so_and_a_library_says_nothing() {
    let (_, out) = audit_file("trust-pure", "def main(): () := ()\n", &[]);
    assert!(
        out.contains("outside itself, it can do nothing: it performs no operation of `IO`"),
        "{out}"
    );
    let (_, out) = audit_file("trust-library", CLEAN, &["--trust"]);
    assert_eq!(
        out,
        "audited 1 theorem: 0 failed, 0 with warnings, 1 passed\n"
    );
}

/// Halves or triples until it reaches 1: nothing shows that it does.
const COLLATZ: &str = "import Std (IO)\n\n\
    def steps: Nat → {Partial} Nat\n  \
    | 0 => 0\n  \
    | 1 => 0\n  \
    | n => 1 + steps (if n % 2 == 0 then n / 2 else 3 * n + 1)\n\n";

/// What the reports say of a program that may not end (SW-8110).
const MAY_NOT_END: &str = "it may not end: the type of `main` says `Partial`";

#[test]
fn a_main_that_says_partial_is_said_to_maybe_not_end() {
    let main = "def main(): {IO, Partial} () := IO.print \"${steps 27}\"\n";
    let program = format!("{COLLATZ}{main}");
    let (code, short) = audit_file("trust-partial", &program, &[]);
    assert_eq!(code, 0, "{short}");
    let line = short.lines().nth(1).unwrap_or_default();
    assert_eq!(
        line,
        format!("  {MAY_NOT_END}, so nothing shows that it does")
    );
    // The same under a namespace, whose `main` has another full name.
    let named = format!("namespace Probe\n\n{program}");
    let (_, out) = audit_file("trust-partial-named", &named, &[]);
    assert_eq!(out, short);
    let (_, out) = audit_file("trust-partial-long", &program, &["--trust"]);
    assert!(out.contains(&MAY_NOT_END.replacen('i', "I", 1)), "{out}");
    let (_, out) = audit_file("trust-partial-json", &program, &["--json"]);
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(json["trust"][0]["partial"], true, "{out}");
}

/// Nothing is said of a `main` whose type has no `Partial`, though code
/// beside it has: one that ran that code would have to say so.
#[test]
fn a_main_without_partial_is_not_said_to_maybe_not_end() {
    let main = "def later: () → {Partial} Nat := () => steps 27\n\n\
        def main(): {IO} () :=\n  \
        let kept := [later]\n  \
        IO.print \"${kept.length}\"\n";
    let program = format!("{COLLATZ}{main}");
    for args in [&[][..], &["--trust"]] {
        let (code, out) = audit_file("trust-ends", &program, args);
        assert_eq!(code, 0, "{out}");
        assert!(
            out.contains("IO.print") && !out.contains("not end"),
            "{out}"
        );
    }
    let (_, out) = audit_file("trust-ends-json", &program, &["--json"]);
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(json["trust"][0]["partial"], false, "{out}");
}

/// A program with SQL text given a meaning three ways: by `.meaning` of a
/// named text (`others`), by a record built by hand with its text inside
/// (`everyone`), and by a definition nothing reaches (`unused`).
const MEANT: &str = r#"import Std (Fail, IO, Sql, byDecision)
import Std.Sql.Kind (TextKind)
import Std.Sql.Way (Kept)

def schema: Sql.Schema := {
  tables = [
    {
      name = "seats",
      columns = [{ name = "who", kind = TextKind, nullable = False }],
      key = ["who"],
      unique = [],
      references = []
    }
  ]
}

def othersText: Sql.Checked schema Text Text := {
  written = Sql.written "select who from seats where who <> $1" (Sql.Shape.of ((who: Text) => who) |> .column "who" (who => who)),
  fits = byDecision
}

def others: Sql.Meant schema (List Text) Text Text :=
  othersText.meaning (me way seats => way.arrange (seats.filter (who => !(who == me))))

def everyone: Sql.Meant schema (List Text) Text Text := {
  checked = {
    written = Sql.written "select who from seats where who = $1" (Sql.Shape.of ((who: Text) => who) |> .column "who" (who => who)),
    fits = byDecision
  },
  means = _ way seats => way.arrange seats
}

def unused: Sql.Meant schema (List Text) Text Text := othersText.meaning (_ _ seats => seats)

theorem leavesMeOut: (Sql.onModel ["ada", "bob"] Kept (() => Fail.toResult (() => others.fetch "ada"))).snd = Ok ["bob"] :=
  byComputing

theorem clean (n: Nat): n + 0 = n := arithmetic

def main (): {IO} () :=
  let seated := Sql.onModel ["ada", "bob"] Kept (() => Fail.toResult (() => others.fetch "ada" ++ everyone.fetch "ada"))
  IO.print "${seated.snd.isOk}"
"#;

/// The audit names the meanings `main` reaches, the hand-built one
/// included, and under each theorem the ones it rests on; what nothing
/// reaches and a theorem about numbers get no line (SW-8064).
#[test]
fn meanings_given_to_sql_text_are_listed_for_main_and_under_theorems() {
    let (code, out) = audit_file("trust-meanings", MEANT, &[]);
    assert_eq!(code, 0, "{out}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        lines[..2],
        [
            "✓ leavesMeOut",
            "    rests on the meaning `others` (a.sw:22) gives to the text `othersText`, which nothing checks against the text",
        ]
    );
    let at = (lines.iter())
        .position(|l| l.contains("given to SQL text"))
        .unwrap_or_else(|| panic!("{out}"));
    assert_eq!(
        lines[at..],
        [
            "  2 meanings given to SQL text, which nothing checks against the text:",
            "    others, everyone",
            "audited 2 theorems: 0 failed, 0 with warnings, 2 passed",
        ]
    );
    let (_, out) = audit_file("trust-meanings-detail", MEANT, &["--trust"]);
    let from = out
        .find("3. Meanings given to SQL text.")
        .unwrap_or_else(|| panic!("{out}"));
    assert_eq!(
        &out[from..],
        "3. Meanings given to SQL text. A statement written as SQL text is run by the\n   \
         database as written. On the model, where tests and proofs are, it is answered\n   \
         by a function its author wrote beside it. Nothing checks the function against\n   \
         the text: a theorem about the program holds on a database only as far as they\n   \
         agree. Each is named by the definition that gives the meaning:\n     \
         others    a.sw:22  of the text `othersText`\n     \
         everyone  a.sw:25  of its SQL text\n\
         audited 2 theorems: 0 failed, 0 with warnings, 2 passed\n"
    );
    let (_, out) = audit_file("trust-meanings-json", MEANT, &["--json"]);
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(json["trust"][0]["meanings"][1]["name"], "everyone");
    let theorems = json["theorems"].as_array().unwrap();
    let rests = |name: &str| {
        let theorem = (theorems.iter()).find(|t| t["name"] == name).unwrap();
        theorem["meanings"].clone()
    };
    assert_eq!(rests("leavesMeOut")[0]["text"], "othersText");
    assert_eq!(
        rests("leavesMeOut")[0]["by"],
        serde_json::json!(["Sql.Checked.meaning"])
    );
    assert!(rests("clean").is_null(), "{out}");
}

/// The meanings under each theorem of an audit's JSON, a line for each:
/// `theorem: definition by what`.
fn meanings_under_theorems(json: &serde_json::Value) -> String {
    let mut found = String::new();
    for theorem in json["theorems"].as_array().unwrap() {
        for meaning in theorem["meanings"].as_array().into_iter().flatten() {
            let by: Vec<&str> = (meaning["by"].as_array().unwrap().iter())
                .map(|by| by.as_str().unwrap())
                .collect();
            found.push_str(&format!(
                "{}: {} by {}\n",
                theorem["name"].as_str().unwrap(),
                meaning["name"].as_str().unwrap(),
                by.join(", ")
            ));
        }
    }
    found
}

/// Each kind of record that holds SQL text beside a function is named when
/// the program makes it by hand, however and wherever it does, and one that
/// the library's functions make isn't (SW-8382).
#[test]
fn records_of_sql_text_made_by_hand_are_listed_under_theorems() {
    let program = include_str!("audit/by-word.sw");
    let (code, out) = audit_file("trust-by-word", program, &["--json", "--no-search"]);
    assert_eq!(code, 0, "{out}");
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        meanings_under_theorems(&json),
        "\
exprFalse: badExpr by Sql.Column, Sql.Expr
columnFalse: badColumn by Sql.Column
orderFalse: badOrder by Sql.Order
conditionFalse: badCondition by Sql.Condition
testFalse: badTest by Sql.Test
totalFalse: badTotal by Sql.Total
choiceFalse: badChoice by Sql.Choice
fromFalse: badFrom by Sql.From
rowsFalse: badRows by Sql.Rows
oneFalse: badOne by Sql.One
queryFalse: badQuery by Sql.Query
readingFalse: badReading by Sql.Reading
unorderedFalse: badUnordered by Sql.Reading.unordered
writeFalse: badWrite by Sql.Write
addFalse: badAdd by Sql.Add
changeFalse: badChange by Sql.Change
orderedFalse: badOrdered by Sql.Ordered
groupsFalse: badGroups by Sql.Groups
fieldFalse: badField by Sql.Field
keysFalse: badKeys by Sql.GroupKeys
referenceFalse: badReference by Sql.Reference
referrerFalse: badReferrer by Sql.Referrer
linkFalse: badLink by Sql.Field, Sql.Link
helper: upward by Sql.Order
byLet: inLet by Sql.Order
byMatch: inMatch by Sql.Order
byText: onlyText by Sql.Order
byRank: onlyRank by Sql.Order
byRebuilding: onlyRank by Sql.Order
byRebuilding: rebuilt by Sql.Order
byIso: throughIso by Sql.Order.iso
byPut: throughPut by Sql.Order
byDefault: inDefault.order by Sql.Order
byFieldDefault: Settings.order by Sql.Order
bySynonym: synonym by Sql.Order
byWrapping: wrapped by Sql.Order
byCopying: onlyRank by Sql.Order
byCopying: copied by Sql.Order
byMixing: mixed by Sql.Order
byNesting: nested by Sql.Order
byLaw: lawful by Sql.Order
byTactic: byCases by Sql.Order
findingFalse: noJob by Sql.Table.finding
byInstance: Job.sorted by Sql.Order
inStatement: inStatement by Sql.Order
inStatedMatch: inStatedMatch by Sql.Order
"
    );
    let main: Vec<&str> = (json["trust"][0]["meanings"].as_array().unwrap().iter())
        .map(|meaning| meaning["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        main,
        [
            "inMatch",
            "onlyRank",
            "throughIso",
            "throughPut",
            "copied",
            "nested",
            "noJob"
        ]
    );
}

#[test]
fn json_lists_what_main_trusts() {
    let (code, out) = audit_file("trust-json", TOUCHES, &["--json"]);
    assert_eq!(code, 0, "{out}");
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    let trust = &json["trust"][0];
    let names: Vec<&str> = (trust["operations"].as_array().unwrap().iter())
        .map(|op| op["name"].as_str().unwrap())
        .collect();
    assert_eq!(names[..2], ["IO.print", "clock.now"]);
    assert!(
        names.contains(&"file.read") && !names.contains(&"net.listen"),
        "{names:?}"
    );
    assert_eq!(trust["operations"][1]["does"], "reads the date and time");
    assert_eq!(trust["operations"][1]["by"], "Clock.real");
    assert!(
        (trust["natives"].as_array().unwrap().iter()).any(|n| n["name"] == "Int.add"),
        "{out}"
    );
}

/// A project's folder with `files` (path and text) under `src`.
fn project(name: &str, files: &[(&str, &str)]) -> TempFolder {
    let dir = folder(name);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    for (path, text) in files {
        std::fs::write(dir.join("src").join(path), text).unwrap();
    }
    dir
}

/// `audit` with `args` in `dir`: (exit code, stdout, stderr).
fn audit_in(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let mut all = vec!["audit", "--no-search"];
    all.extend(args);
    let output = stitchwort(dir, &all);
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// SW-8650: a project's program is listed as a file's is, for its
/// namespace, one above it, the whole project, or `main` named in full.
#[test]
fn a_project_s_program_is_listed_as_a_file_s_is() {
    let desk = format!("namespace Shop.Desk\n\n{TOUCHES}");
    let dir = project(
        "trust-project",
        &[
            ("desk.sw", &desk),
            ("sums.sw", "namespace Shop.Sums\n\ndef one: Nat := 1\n"),
        ],
    );
    let (_, alone) = audit_file("trust-project-alone", TOUCHES, &["--no-search"]);
    let expected = format!("Shop.Desk.main:\n{alone}");
    let path = dir.join("src/desk.sw");
    for target in [
        &["Shop.Desk"][..],
        &["Shop"],
        &[],
        &["Shop.Desk.main"],
        &[path.to_str().unwrap()],
        &["Shop.Desk", "Shop.Desk.main"],
    ] {
        let (code, out, err) = audit_in(&dir, target);
        assert_eq!(code, 0, "{target:?}: {err}");
        assert_eq!(out, expected, "{target:?}");
    }
    let (_, out, _) = audit_in(&dir, &["--trust", "Shop.Desk"]);
    assert!(out.contains("reads the date and time"), "{out}");
    let (code, out, _) = audit_in(&dir, &["--json", "Shop.Desk"]);
    assert_eq!(code, 0, "{out}");
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(json["trust"][0]["program"], "Shop.Desk.main");
    assert!(
        json["trust"][0]["file"]
            .as_str()
            .unwrap()
            .ends_with("desk.sw")
    );
    assert_eq!(json["trust"][0]["operations"][1]["name"], "clock.now");
    assert_eq!(json["unlisted_programs"], serde_json::json!([]));
    // No program there: said, not left out.
    let (code, out, err) = audit_in(&dir, &["Shop.Sums"]);
    assert_eq!(code, 0, "{err}");
    assert!(!out.contains("trusts"), "{out}");
    assert!(
        err.contains(
            "there is no `main` in `Shop.Sums`, so there is no program to list the trust of"
        ),
        "{err}"
    );
}

/// Of several programs none is chosen: the note names them and how to ask.
/// A namespace's own `main` comes before those under it.
#[test]
fn of_a_project_s_several_programs_one_is_asked_for() {
    let print = |ns: &str| format!("namespace {ns}\n\ndef main(): {{IO}} () := IO.print \"x\"\n");
    let (a, b) = (print("Shop.Desk"), print("Shop.Desk.Old"));
    let dir = project("trust-several", &[("a.sw", &a), ("b.sw", &b)]);
    let (code, out, err) = audit_in(&dir, &["Shop"]);
    assert_eq!(code, 0, "{err}");
    assert!(!out.contains("trusts"), "{out}");
    assert!(
        err.contains(
            "`Shop` has 2 programs (`Shop.Desk.main`, `Shop.Desk.Old.main`): name one, as in \
             `stitchwort audit Shop.Desk.main`"
        ),
        "{err}"
    );
    let (_, out, _) = audit_in(&dir, &["--json"]);
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        json["unlisted_programs"],
        serde_json::json!(["Shop.Desk.Old.main", "Shop.Desk.main"])
    );
    let (_, out, err) = audit_in(&dir, &["Shop.Desk"]);
    assert!(out.starts_with("Shop.Desk.main:\n"), "{out}");
    assert!(!err.contains("programs"), "{err}");
}

/// A `main` that can't be run has no list, and the audit says why.
#[test]
fn a_main_that_can_t_be_run_is_said_to_have_no_list() {
    let source = "namespace Shop\n\nimport Std (Clock)\n\n\
        def main(): {Clock, IO} () := IO.print \"${(Clock.now ()).toMicros}\"\n";
    let dir = project("trust-not-run", &[("a.sw", source)]);
    let (code, _, err) = audit_in(&dir, &["Shop"]);
    let (named, _, named_err) = audit_in(&dir, &["Shop.main"]);
    let (missing, _, missing_err) = audit_in(&dir, &["Shop.mian"]);
    assert_eq!(code, 0, "{err}");
    let why = "`main` must have type `() -> {IO} ()`";
    assert!(
        err.contains(&format!("what `Shop.main` trusts isn't listed: {why}")),
        "{err}"
    );
    assert_eq!(named, 1);
    assert!(named_err.contains(why), "{named_err}");
    assert_eq!(missing, 1);
    assert!(
        missing_err.contains("there's no theorem `Shop.mian`"),
        "{missing_err}"
    );
}

/// An instance of the program's own that says how the database treats a
/// type, and a definition that asks the database itself, are named under the
/// theorems that rest on them and for `main`; the library's own instances
/// and reads aren't (SW-8411, SW-8412). Of how a column holds a type, only an
/// instance other than the one that is found is (SW-8847), and so of the order
/// that `least` and `greatest` take (SW-8862). What the compiler made
/// for a definition goes by the definition's name (SW-8880).
#[test]
fn instances_about_the_database_and_direct_asks_are_listed() {
    let program = include_str!("audit/by-instance.sw");
    let (code, out) = audit_file("trust-by-instance", program, &["--json", "--no-search"]);
    assert_eq!(code, 0, "{out}");
    let json: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        meanings_under_theorems(&json),
        "\
ranked: Minutes.ranked by Sql.Ranked
throughOption: Minutes.ranked by Sql.Ranked
numeric: Minutes.numeric by Sql.Numeric
extremal: Minutes.extremal by Sql.Extremal
dated: Local.dated by Sql.Dated
worded: Name.worded by Sql.Worded
byName: backwards by Sql.Ranked
inStatement: inStatement by Sql.Ranked
borrowed: borrowed by Sql.Ranked
borrowedByName: codePoints by Sql.Ranked
added: Minutes.addend by Sql.Addend
updated: notes by Sql.ByCodePoint
asked: count by Sql.ask
compared: compared by Sql.Stored
rankedThrough: shortFirst by Sql.Stored
byLet: tookTwo by Sql.Stored
byPlain: restTwo by Sql.Stored
byGeneric: byGeneric by Sql.Stored
tookTwoHidden.unfold: tookTwoHidden by Sql.Stored
byOpaque: tookTwoHidden by Sql.Stored
turned: turned by Ord
turnedThrough: turnedThrough by Ord
"
    );
    let (_, out) = audit_file("trust-by-instance-text", program, &["--no-search"]);
    for line in [
        "    rests on what `Minutes.ranked` (a.sw:59) says of the database as the program's own `Sql.Ranked`, which nothing checks\n",
        "    rests on `count` (a.sw:111), which performs `Sql.ask` itself: what it does with a real database's answer, nothing checks\n",
        "  2 instances that say how the database treats a type, which nothing checks:\n    Minutes.ranked, Minutes.extremal\n",
        "  1 definition that asks the database itself, and may tell it from the model:\n    count\n",
    ] {
        assert!(out.contains(line), "{line}{out}");
    }
}

/// A file's `main` is found under the file's own namespace, and a file with
/// none is told which name was looked for, on the error stream: the output
/// stays the theorems' report.
#[test]
fn a_namespaced_main_is_listed_and_a_file_with_no_main_is_told_what_was_looked_for() {
    let run = |name: &str, source: &str| {
        let dir = folder(name);
        std::fs::write(dir.join("a.sw"), source).unwrap();
        let output = stitchwort(&dir, &["audit", "a.sw", "--no-search"]);
        (
            String::from_utf8(output.stdout).unwrap(),
            String::from_utf8(output.stderr).unwrap(),
        )
    };
    let program = "import Std (IO)\n\ndef main(): {IO} () := IO.print \"hello\"\n";
    let (bare, _) = run("main-bare", program);
    assert!(bare.contains("IO.print"), "{bare}");
    let (named, said) = run("main-named", &format!("namespace Probe\n\n{program}"));
    assert_eq!(named, bare, "{said}");
    assert!(!said.contains("Probe.main"), "{said}");
    let library = "theorem clean (n: Nat): n + 0 = n := arithmetic\n";
    let (out, said) = run("main-none", library);
    assert!(!out.contains("main"), "{out}");
    assert!(said.contains("`main`"), "{said}");
    let (out, said) = run("main-none-named", &format!("namespace Probe\n\n{library}"));
    assert!(!out.contains("main"), "{out}");
    assert!(said.contains("`Probe.main`"), "{said}");
}

/// The guide's service: what its owner is told it can touch.
#[test]
fn the_guide_s_service_can_listen_print_and_read_its_port_and_nothing_else() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let output = stitchwort(
        &repo,
        &["audit", "docs/guide/examples/quotes.sw", "--no-search"],
    );
    let out = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<&str> = out.lines().collect();
    let at = (lines.iter())
        .position(|l| l.contains("outside itself"))
        .unwrap_or_else(|| panic!("{out}"));
    let until = (lines.iter())
        .position(|l| l.contains("definitions run as"))
        .unwrap_or_else(|| panic!("{out}"));
    let line = &lines[at..until].join(" ");
    for name in [
        "IO.print",
        "clock.elapsed",
        "net.listen",
        "net.accept",
        "net.send",
        "stop.heed",
        // `PORT`, which `main` reads before it listens.
        "env.get",
    ] {
        assert!(line.contains(name), "{line}");
    }
    // Nor connect: `Http.serve` runs on `Net.listenOnly`, so a service
    // that only answers isn't said to be able to call out.
    for name in ["file.", "IO.readLine", "IO.args", "net.connect"] {
        assert!(!line.contains(name), "{line}");
    }
}

/// SW-9022: how much came from the check cache, and how much was checked, in
/// `--json` and in a note beside the report, which stays as it was.
#[test]
fn an_audit_says_how_much_came_from_the_check_cache() {
    let dir = project(
        "cache-share",
        &[(
            "a.sw",
            "namespace A\n\ndef one: Nat := 1\n\ntheorem oneIs: one = 1 := byComputing\n",
        )],
    );
    let cache = crate::library::RunCache::new();
    let audit = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["audit", "--no-search"])
            .args(cache.flags())
            .args(args)
            .current_dir(&dir)
            .output()
            .unwrap();
        (
            String::from_utf8(output.stdout).unwrap(),
            String::from_utf8(output.stderr).unwrap(),
        )
    };
    let json = || -> serde_json::Value { serde_json::from_str(&audit(&["--json"]).0).unwrap() };
    let first = json();
    assert!(first["checked"]["files"].as_u64() >= Some(1), "{first}");
    assert_eq!(first["checked"]["declarations"], 2, "{first}");
    // All of it was kept by the first run.
    let again = json();
    assert_eq!(
        again["checked"],
        serde_json::json!({ "files": 0, "declarations": 0 })
    );
    let files = again["from_cache"]["files"].as_u64().unwrap();
    assert!(files >= 1, "{again}");
    assert_eq!(first["theorems"], again["theorems"]);
    let (report, note) = audit(&[]);
    assert_eq!(
        report,
        "audited 1 theorem: 0 failed, 0 with warnings, 1 passed\n"
    );
    assert!(
        note.contains(&format!(
            "note: taken from the check cache, not checked again: {files} of {files} library \
             files and namespaces. `--no-cache` checks everything\n"
        )),
        "{note}"
    );
}

/// A library theorem named in full is audited with the files it rests on, not
/// the whole library (SW-7795: 180 s for one that takes 3): an error in
/// another file isn't met. One in its own file is.
#[test]
fn a_library_theorem_is_audited_without_the_rest_of_the_library() {
    let dir = folder("library-name");
    let std = dir.join("std");
    copy_dir(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let file = std.join("BiMap/BiMap.sw");
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(
        &file,
        text + "\ntheorem BiMap.broken: 1 = 2 := byComputing\n",
    )
    .unwrap();
    let audit = |name: &str| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["audit", name, "--json", FRESH]);
        command.env("STITCHWORT_STD_DIR", &std).fresh_output()
    };
    let output = audit("Std.Bool.orOfNotTrue");
    let out = String::from_utf8(output.stdout).unwrap();
    let report: serde_json::Value = serde_json::from_str(&out).expect(&out);
    assert_eq!(report["ok"], true, "{report}");
    assert_eq!(report["summary"]["theorems"], 1, "{report}");
    assert_eq!(report["theorems"][0]["name"], "Std.Bool.orOfNotTrue");
    let output = audit("Std.BiMap.broken");
    let err = String::from_utf8(output.stderr).unwrap();
    assert!(
        !output.status.success() && err.contains("E-STD-BROKEN"),
        "{err}"
    );
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let to = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &to);
        } else {
            std::fs::copy(entry.path(), to).unwrap();
        }
    }
}
