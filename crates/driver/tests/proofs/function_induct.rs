//! Functional induction, `f.induct` (docs/proposals/function-equations.md
//! §5, stage 2a): the statements generated for each kind of recursion and
//! split, in the unfolding form with a fixed prefix and cases named after
//! the equations, and what isn't generated, with the reason.

use crate::common::{BIG_STACK, STACK};
use stitchwort_core::{Name, Term};
use stitchwort_driver::driver::Session;

const SOURCE: &str = r#"
import Std (Bool, Eq, List, Nat, Option, Void)

def len: List Nat → Nat
  | Nil => 0
  | Cons x xs => Succ (len xs)

-- A fixed prefix (`k`) and a `Bool` `if`.
def countAbove (k: Nat): List Nat → Nat
  | Nil => 0
  | Cons x xs => if Nat.leq k x then Succ (countAbove k xs) else countAbove k xs

-- A named `match` on a `Bool`.
def firstBig: List Nat → Option Nat
  | Nil => None
  | Cons x rest =>
    match big: Nat.leq 10 x with
      | True => Some x
      | False => firstBig rest

-- D2186: the `else` of `fresh: b = False` is `notFresh: b = True`.
def countFresh: List Bool → Nat
  | Nil => 0
  | Cons b rest => if fresh: b = False then 1 + countFresh rest else countFresh rest

-- `decreasing`, nested `if h:`.
def down (n: Nat) (acc: Nat): Nat
    decreasing n
:=
  if h: n = 0 then acc
  else if small: n < 5 then down (n - 1) (acc + 1) [decreasing := arithmetic]
  else down (n - 2) (acc + 2) [decreasing := arithmetic]

-- A lifted `match` on an expression, with a field.
def lastOr (d: Nat): List Nat → Nat
  | Nil => d
  | Cons x rest =>
    match List.head rest with
      | Some y => lastOr y rest
      | None => x

-- Two calls, and an overlap hypothesis the proof establishes.
type Number =
  | Regular (value: Nat)
  | Pair (left: Number) (right: Number)

def ex (depth: Nat): Number → Nat
  | Regular _ => 0
  | Pair (Regular a) (Regular b) => if 4 ≤ depth then a + b else 0
  | Pair left right => ex (depth + 1) left + ex (depth + 1) right

-- An overlap that differs below the top (`[number]` against `Cons a (Cons
-- b c)`).
def rating (choose: List Bool → Bool): (columns: Nat) → List (List Bool) → Option (List Bool)
  | _, [number] => Some number
  | Zero, _ => None
  | Succ later, numbers => rating choose later numbers |> Option.map (Cons True)

-- Not generated: a call under a binder whose argument is the bound
-- variable.
def lengths: Nat → List Nat → List Nat
  | Zero, xs => xs
  | Succ n, xs => List.map xs (x => List.length (lengths n [x]))

def gcd (a: Nat) (b: Nat): Nat
    decreasing b
:=
  if h: b = 0 then a else gcd b (a % b) [decreasing := Nat.modLess a b h]

-- A nested call: the inner call's `ih` first.
def ack: Nat → Nat → Nat
  | Zero, j => Succ j
  | Succ k, Zero => ack k 1
  | Succ k, Succ j => ack k (ack (Succ k) j)

-- Not recursive: no `induct`.
def double (n: Nat): Nat := n + n
"#;

/// `ty`, a closed `Π` type, with every binder's name shown.
fn statement(g: &stitchwort_core::Ev, ty: &Term) -> String {
    let mut names: Vec<Name> = Vec::new();
    let mut out = String::new();
    let mut t = ty.strip_loc();
    while let Term::Pi(x, icit, dom, cod, _) = t {
        let shown = stitchwort_core::pretty::term(g, &names, dom);
        let (open, close) = if icit.is_implicit() {
            ("[", "]")
        } else {
            ("(", ")")
        };
        out += &format!("{open}{x}: {shown}{close} → ");
        names.push(x.clone());
        t = cod.strip_loc();
    }
    out + &stitchwort_core::pretty::term(g, &names, t)
}

fn with_source(source: String, f: impl FnOnce(&Session) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            if let Err(errors) = session.load("induct.sw", &source) {
                panic!("doesn't load: {errors:#?}");
            }
            f(&session);
        })
        .unwrap()
        .join()
        .unwrap();
}

fn generated(session: &Session, name: &str) -> String {
    let g = &session.elab.ev();
    let def = g
        .env
        .defs()
        .iter()
        .rev()
        .find(|d| &**d.name() == name)
        .unwrap_or_else(|| panic!("`{name}` isn't generated: {}", skipped(session, name)));
    assert!(def.theorem(), "`{name}` is a theorem");
    statement(g, def.ty())
}

fn skipped(session: &Session, name: &str) -> String {
    let g = &session.elab.ev();
    session
        .elab
        .equation_skips()
        .iter()
        .find(|(id, s, _)| format!("{}.{s}", g.env.defs()[id.0].name()) == name)
        .map(|(_, _, why)| why.clone())
        .unwrap_or_else(|| panic!("`{name}` isn't recorded as skipped"))
}

#[test]
fn each_kind_of_recursion_and_split() {
    with_source(SOURCE.to_string(), |s| {
        // (The printer leaves out the names of binders inside a binder's
        // type: `notArm2`, `ih`.)
        let cases = [
            (
                "len.induct",
                "(motive: List Nat → Nat → Prop) → (eq1: motive [] 0) → \
                 (eq2: (x: Nat) → (xs: List Nat) → motive xs (len xs) → \
                 motive [x, ..xs] (Succ (len xs))) → (x: List Nat) → motive x (len x)",
            ),
            (
                "countAbove.induct",
                "(k: Nat) → (motive: List Nat → Nat → Prop) → (eq1: motive [] 0) → \
                 (eq2IfTrue: (x: Nat) → (xs: List Nat) → k ≤ x → motive xs (countAbove k xs) → \
                 motive [x, ..xs] (Succ (countAbove k xs))) → \
                 (eq2IfFalse: (x: Nat) → (xs: List Nat) → (k ≤ x) = False → \
                 motive xs (countAbove k xs) → motive [x, ..xs] (countAbove k xs)) → \
                 (x: List Nat) → motive x (countAbove k x)",
            ),
            (
                "firstBig.induct",
                "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] None) → \
                 (eq2True: (x: Nat) → (rest: List Nat) → 10 ≤ x → motive [x, ..rest] (Some x)) → \
                 (eq2False: (x: Nat) → (rest: List Nat) → (10 ≤ x) = False → \
                 motive rest (firstBig rest) → motive [x, ..rest] (firstBig rest)) → \
                 (x: List Nat) → motive x (firstBig x)",
            ),
            (
                "countFresh.induct",
                "(motive: List Bool → Nat → Prop) → (eq1: motive [] 0) → \
                 (eq2IfTrue: (b: Bool) → (rest: List Bool) → b = False → \
                 motive rest (countFresh rest) → motive [b, ..rest] (1 + countFresh rest)) → \
                 (eq2IfFalse: (b: Bool) → (rest: List Bool) → b → \
                 motive rest (countFresh rest) → motive [b, ..rest] (countFresh rest)) → \
                 (x: List Bool) → motive x (countFresh x)",
            ),
            (
                "down.induct",
                "(motive: Nat → Nat → Nat → Prop) → \
                 (eqIfTrue: (n: Nat) → (acc: Nat) → n = 0 → motive n acc acc) → \
                 (eqIfFalseIfTrue: (n: Nat) → (acc: Nat) → n ≠ 0 → n < 5 → \
                 motive (n - 1) (acc + 1) (down (n - 1) (acc + 1)) → \
                 motive n acc (down (n - 1) (acc + 1))) → \
                 (eqIfFalseIfFalse: (n: Nat) → (acc: Nat) → n ≠ 0 → ¬(n < 5) → \
                 motive (n - 2) (acc + 2) (down (n - 2) (acc + 2)) → \
                 motive n acc (down (n - 2) (acc + 2))) → \
                 (n: Nat) → (acc: Nat) → motive n acc (down n acc)",
            ),
            (
                "lastOr.induct",
                "(motive: Nat → List Nat → Nat → Prop) → (eq1: (d: Nat) → motive d [] d) → \
                 (eq2Some: (d: Nat) → (x: Nat) → (rest: List Nat) → (y: Nat) → \
                 rest.head = Some y → motive y rest (lastOr y rest) → \
                 motive d [x, ..rest] (lastOr y rest)) → \
                 (eq2None: (d: Nat) → (x: Nat) → (rest: List Nat) → rest.head = None → \
                 motive d [x, ..rest] x) → \
                 (d: Nat) → (x: List Nat) → motive d x (lastOr d x)",
            ),
            (
                "ex.induct",
                "(motive: Nat → Number → Nat → Prop) → \
                 (eq1: (depth: Nat) → (value: Nat) → motive depth (Regular value) 0) → \
                 (eq2IfTrue: (depth: Nat) → (a: Nat) → (b: Nat) → 3 < depth → \
                 motive depth (Pair (Regular a) (Regular b)) (a + b)) → \
                 (eq2IfFalse: (depth: Nat) → (a: Nat) → (b: Nat) → (3 < depth) = False → \
                 motive depth (Pair (Regular a) (Regular b)) 0) → \
                 (eq3: (depth: Nat) → (left: Number) → (right: Number) → \
                 (∀ (a b: Nat) => left = Regular a → right ≠ Regular b) → \
                 motive (depth + 1) left (ex (depth + 1) left) → \
                 motive (depth + 1) right (ex (depth + 1) right) → \
                 motive depth (Pair left right) (ex (depth + 1) left + ex (depth + 1) right)) → \
                 (depth: Nat) → (x: Number) → motive depth x (ex depth x)",
            ),
        ];
        let mut wrong = Vec::new();
        for (name, want) in cases {
            let got = generated(s, name);
            if got != want {
                wrong.push(format!("{name}:\n  {got}"));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        // An overlap below the top of the pattern is established too.
        generated(s, "rating.induct");
        let ack = generated(s, "ack.induct");
        assert!(
            ack.contains(
                "(eq3: (k: Nat) → (j: Nat) → motive (Succ k) j (ack (Succ k) j) → \
                 motive k (ack (Succ k) j) (ack k (ack (Succ k) j)) → \
                 motive (Succ k) (Succ j) (ack k (ack (Succ k) j)))"
            ),
            "{ack}"
        );
        let why = skipped(s, "lengths.induct");
        assert!(why.contains("binder"), "{why}");
        // `gcd`'s `else` uses `h` only in `%`'s inert proof (SW-1429).
        generated(s, "gcd.induct");
        // Not recursive: neither made nor recorded.
        let g = &s.elab.ev();
        assert!(!g.env.defs().iter().any(|d| &**d.name() == "double.induct"));
        assert!(
            !s.elab
                .equation_skips()
                .iter()
                .any(|(id, x, _)| x == "induct" && &**g.env.defs()[id.0].name() == "double")
        );
    });
}

/// A lifted `match` with a nested pattern (`Some (MkPair v next)`, SW-1073):
/// its alternative's variables are the pattern's, and the equation is
/// `e = Some (MkPair v next)`. The library's `List.unfold` is one.
#[test]
fn a_nested_pattern_in_a_lifted_match() {
    let source = r#"
import Std (Eq, Fin, List, Nat, Option, Pair, Void)

def deep: List (Pair (Pair Nat Nat) Nat) → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some (MkPair (MkPair a b) c) => a + b + c + deep rest

-- Two nested fields, both split.
def both: List (Pair (Pair Nat Nat) (Pair Nat Nat)) → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some (MkPair (MkPair a b) (MkPair c e)) => a + b + c + e + both rest

-- A later constructor field (`w`) whose type mentions the nested field (`q`).
type Sig =
  | MkSig (q: Pair Nat Nat) (w: Fin (Pair.fst q))

def dependent: List Sig → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some (MkSig (MkPair a b) w) => a + b + dependent rest

-- The dependency check's index (SW-1074): `w` depends on the nested field
-- `q` two fields back, so it is skipped; in `S3` it depends on `n`, a field
-- before the nested one, which splitting `q` leaves alone.
type S2 =
  | MkS2 (q: Pair Nat Nat) (n: Nat) (w: Fin (Pair.fst q))

def dependentFar: List S2 → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some (MkS2 (MkPair a b) n w) => a + b + n + dependentFar rest

type S3 =
  | MkS3 (n: Nat) (q: Pair Nat Nat) (w: Fin n)

def dependentBefore: List S3 → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some (MkS3 n (MkPair a b) w) => a + b + n + dependentBefore rest

-- A nested pattern with several constructors one level further in.
def nestedDeeper: List (Pair (Option Nat) Nat) → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some (MkPair None c) => c
      | Some (MkPair (Some k) c) => k + c + nestedDeeper rest

-- A nested pattern whose inner type has several constructors.
def nestedMulti: List (Option Nat) → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some None => 1
      | Some (Some k) => k + nestedMulti rest

theorem unfoldNone (seed: s) (step: s → Option (Pair a s)) (measure: s → Nat)
    (shrinks: (x: s) → (y: s) → (v: a) → step x = Some (MkPair v y) → measure y < measure x):
    step seed = None → List.unfold seed step measure shrinks = [] :=
  List.unfold.induct (seed step measure shrinks result => step seed = None → result = [])
    (seed step measure shrinks found same => byComputing)
    (seed step measure shrinks v next found ih same =>
      Void.impossible (Option.noneNotSome (MkPair v next) (rewrite same at found then found)))
    seed step measure shrinks
"#;
    with_source(source.to_string(), |s| {
        let deep = generated(s, "deep.induct");
        assert!(
            deep.contains(
                "(eq2Alt2: (x: ((Nat, Nat), Nat)) → (rest: List ((Nat, Nat), Nat)) → \
                 (a: Nat) → (b: Nat) → (c: Nat) → rest.head = Some ((a, b), c) → \
                 motive rest (deep rest) → motive [x, ..rest] (a + b + c + deep rest))"
            ),
            "{deep}"
        );
        let both = generated(s, "both.induct");
        assert!(
            both.contains(
                "(eq2Alt2: (x: ((Nat, Nat), Nat, Nat)) → \
                 (rest: List ((Nat, Nat), Nat, Nat)) → \
                 (a: Nat) → (b: Nat) → (c: Nat) → (e: Nat) → \
                 rest.head = Some ((a, b), c, e) → \
                 motive rest (both rest) → \
                 motive [x, ..rest] (a + b + c + e + both rest))"
            ),
            "{both}"
        );
        let why = skipped(s, "dependent.induct");
        assert!(why.contains("depends on the nested field"), "{why}");
        let why = skipped(s, "dependentFar.induct");
        assert!(
            why.contains("`w`") && why.contains("depends on the nested field `q`"),
            "{why}"
        );
        let before = generated(s, "dependentBefore.induct");
        assert!(
            before.contains(
                "(n: Nat) → (a: Nat) → (b: Nat) → (w: Fin n) → \
                 rest.head = Some (MkS3 n (a, b) w)"
            ),
            "{before}"
        );
        let deeper = generated(s, "nestedDeeper.induct");
        assert!(
            deeper.contains("(c: Nat) → rest.head = Some (None, c) → motive")
                && deeper.contains("(k: Nat) → (c: Nat) → rest.head = Some (Some k, c) → motive"),
            "{deeper}"
        );
        let multi = generated(s, "nestedMulti.induct");
        assert!(
            multi.contains("rest.head = Some None → motive")
                && multi.contains("(k: Nat) → rest.head = Some (Some k) → motive"),
            "{multi}"
        );
        let unfold = generated(s, "List.unfold.induct");
        let shrinks =
            "(shrinks: ∀ (x y: s) (v: a) => step x = Some (v, y) → measure y < measure x)";
        let want = format!(
            "[s: Type] → [a: Type] → (motive: s → (step: s → Option (a, s)) → \
             (measure: s → Nat) → (∀ (x y: s) (v: a) => step x = Some (v, y) → \
             measure y < measure x) → List a → Prop) → \
             (eqNone: (seed: s) → (step: s → Option (a, s)) → (measure: s → Nat) → {shrinks} → \
             step seed = None → motive seed step measure shrinks []) → \
             (eqAlt2: (seed: s) → (step: s → Option (a, s)) → (measure: s → Nat) → {shrinks} → \
             (v: a) → (next: s) → step seed = Some (v, next) → \
             motive next step measure shrinks (List.unfold next step measure shrinks) → \
             motive seed step measure shrinks [v, ..List.unfold next step measure shrinks]) → \
             (seed: s) → (step: s → Option (a, s)) → (measure: s → Nat) → {shrinks} → \
             motive seed step measure shrinks (List.unfold seed step measure shrinks)"
        );
        assert_eq!(unfold, want);
    });
}

/// A lifted `match` with a catch-all alternative (SW-1073): its case takes
/// the hypotheses that the earlier alternatives didn't match, as the
/// equation does, proved at each constructor the catch-all takes, number
/// literals and nested patterns split as far as they go (SW-2868).
#[test]
fn a_catch_all_in_a_lifted_match() {
    let source = r#"
import Std (Eq, List, Nat, Option, Ord, Ordering)

def below (k: Nat): List Nat → Nat
  | Nil => 0
  | Cons x rest =>
    match Ord.compare x k with
      | Less => Succ (below k rest)
      | _ => below k rest

-- The earlier alternative has a field: `notSome: (y: Nat) → … = Some y → Void`.
def skipTo (d: Nat): List Nat → Nat
  | Nil => d
  | Cons x rest =>
    match List.head rest with
      | Some y => skipTo y rest
      | _ => x

-- A catch-all after two constructors of three leaves one for it.
def third: List Ordering → Nat
  | Nil => 0
  | Cons x rest =>
    match x with
      | Less => 1
      | Equal => third rest
      | _ => third rest

def literal: List Nat → Nat
  | Nil => 0
  | Cons x rest =>
    match x % 3 with
      | 0 => Succ (literal rest)
      | 2 => literal rest
      | _ => literal rest

-- `Some n` after `Some 0` takes `n ≠ 0`, proved where `n` is `Succ`.
def overlap: List Nat → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | None => 0
      | Some 0 => overlap rest
      | Some n => n + overlap rest

-- A catch-all after a nested pattern on a field of a parameter's type:
-- told apart at the closed `Option (Option Nat)`, not at `Option (Option a)`.
def closed: List (Option Nat) → Nat
  | Nil => 0
  | Cons x rest =>
    match List.head rest with
      | Some None => 1
      | _ => closed rest

def generic (d: a): List (Option a) → a
  | Nil => d
  | Cons x rest =>
    match List.head rest with
      | Some None => d
      | _ => generic d rest
"#
    .to_string();
    with_source(source, |session| {
        let below = generated(session, "below.induct");
        assert!(
            below.contains("→ Ord.compare x k = Less → motive")
                && below.contains("→ Ord.compare x k ≠ Less → motive"),
            "{below}"
        );
        let skip_to = generated(session, "skipTo.induct");
        assert!(
            skip_to.contains("(∀ (y: Nat) => rest.head ≠ Some y) → motive"),
            "{skip_to}"
        );
        generated(session, "third.induct");
        let literal = generated(session, "literal.induct");
        assert!(
            literal.contains("→ x % 3 = 2 → motive")
                && literal.contains("→ x % 3 ≠ 0 → x % 3 ≠ 2 → motive"),
            "{literal}"
        );
        let overlap = generated(session, "overlap.induct");
        assert!(
            overlap.contains("(n: Nat) → rest.head = Some n → n ≠ 0 → motive"),
            "{overlap}"
        );
        let closed = generated(session, "closed.induct");
        assert!(
            closed.contains("rest.head ≠ Some None → motive"),
            "{closed}"
        );
        let why = skipped(session, "generic.induct");
        assert!(why.contains("a type parameter's"), "{why}");
    });
}

/// A call on a variable that an arm has matched to a number literal, or to a
/// value with one in it (SW-9281): the hypothesis is about the literal, which
/// the termination check relates to nothing, and the proof says the variable.
#[test]
fn a_call_on_a_variable_matched_to_a_number() {
    let source = r#"
import Std (Char, Eq, List, Nat, Option)

def tail (n: Nat) (again: Bool): Nat := match n with
  | 0 => 0
  | Succ m =>
    match m with
      | 7 => tail m again
      | _ => 1

-- Only the definition's own choice of variable is seen to end: the two
-- parameters swap.
def swapped (a: Nat) (b: Nat): Nat := match a, b with
  | Succ x, Succ y =>
    match x, y with
      | 7, 7 => swapped y x
      | _, _ => 1
  | _, _ => 0

def quoted (xs: List Char): Nat := match xs with
  | [] => 0
  | [_, ..ys] =>
    match ys with
      | ['a', 'b'] => quoted ys
      | ['\\', '"', ..more] => 1 + quoted ys
      | _ => 1

-- Not the last step: the variable is the literal by a premise.
def under (n: Nat): Nat := match n with
  | 0 => 0
  | Succ m =>
    1
      + (match m with
        | 7 => under m
        | _ => 1)

-- Beside a premise that binds a part.
def beside (n: Nat) (xs: List Nat): Nat := match n with
  | 0 => 0
  | Succ m =>
    1
      + (match m with
        | 7 =>
          match xs with
            | [_, ..rest] => beside m xs
            | _ => 1
        | _ => 1)
"#;
    with_source(source.to_string(), |session| {
        let tail = generated(session, "tail.induct");
        assert!(tail.contains("motive 7 again (tail 7 again)"), "{tail}");
        let swapped = generated(session, "swapped.induct");
        assert!(swapped.contains("motive 7 7 (swapped 7 7)"), "{swapped}");
        generated(session, "quoted.induct");
        let under = generated(session, "under.induct");
        assert!(
            under.contains("(m = 7 → motive 7 (under 7)) → motive (Succ m)"),
            "{under}"
        );
        generated(session, "beside.induct");
    });
}

/// A pattern of three literals or more, where the arm that goes past one item
/// is also taken when an earlier arm stopped part of the way: there the rest of
/// the list is a literal too, which no hypothesis says as it is stated
/// (SW-9387).
#[test]
fn a_call_after_an_arm_that_stopped_part_of_the_way() {
    let source = r#"
import Std (Char, Eq, List, Nat, Option, Text)

def three: List Char → List Char
  | ['a', 'b', 'c', ..rest] => three rest
  | [c, ..rest] => [c, ..three rest]
  | [] => []

def four: List Char → Nat
  | ['a', 'b', 'c', 'd', ..rest] => four rest
  | [_, ..rest] => 1 + four rest
  | [] => 0

def prefixed: List Char → Nat
  | "abc" ++ rest => 1 + prefixed rest
  | [_, ..rest] => prefixed rest
  | [] => 0

def numbers: List Nat → Nat
  | [7, 8, 300, ..rest] => 1 + numbers rest
  | [_, ..rest] => numbers rest
  | [] => 0

def options: List (Option Nat) → Nat
  | [Some 3, None, Some 4, ..rest] => 1 + options rest
  | [_, ..rest] => options rest
  | [] => 0

def pairs: List (Nat, Char) → Nat
  | [(1, 'a'), (2, 'b'), (3, 'c'), ..rest] => 1 + pairs rest
  | [_, ..rest] => pairs rest
  | [] => 0

def nested: List (List Nat) → Nat
  | [[1, 2], [3], ..rest] => 1 + nested rest
  | [_, ..rest] => nested rest
  | [] => 0

def shrink (xs: List Char): Nat
    decreasing xs.length
:=
  match xs with
    | ['a', 'b', 'c', ..rest] => shrink rest
    | [_, ..rest] => shrink rest
    | [] => 0
"#;
    with_source(source.to_string(), |session| {
        for f in [
            "three", "four", "prefixed", "numbers", "options", "pairs", "nested",
        ] {
            generated(session, &format!("{f}.induct"));
        }
        // Its leaves hold a decrease proof each, so its arm is no one case;
        // it has the equation all the same.
        generated(session, "shrink.eq2");
        let why = skipped(session, "shrink.induct");
        assert!(why.contains("no one right side"), "{why}");
    });
}

/// A recursive call in a lifted `match`'s scrutinee or an `if`'s condition
/// is made before the branch is chosen, so every case below it has its
/// hypothesis, before the right side's, and no case lists one statement
/// twice (SW-5170, design A of docs/proposals/function-induct-scrutinee.md).
/// Whole statements, so that a missing, doubled or misplaced hypothesis
/// shows: `weave`'s call swaps two lists of one type and changes `k`, so an
/// index slip would still be a legal call.
#[test]
fn calls_in_a_scrutinee_or_condition_get_hypotheses() {
    let source = "
import Std (Eq, List, Nat, Option)

def count: List Nat → Option Nat
  | [] => None
  | [x, ..rest] =>
    match count rest with
      | None => Some x
      | Some n => Some (n + 1)

-- The scrutinee's call again in an alternative: one `ih`.
def settle (xs: List Nat): Option Nat
    decreasing xs.length
:=
  match xs with
    | [] => None
    | [_, ..rest] =>
      if shorter: rest.length < xs.length then
        match settle rest with
          | None => None
          | Some _ => settle rest
      else None

-- A catch-all: its premise mentions the call under a binder, and its
-- right side makes the call again; one `ih`.
def tally: List Nat → Option Nat
  | [] => None
  | [x, ..rest] =>
    match tally rest with
      | Some n => Some (n + x)
      | _ => tally rest

def flag: List Nat → Option Nat
  | [] => None
  | [x, ..rest] => if flag rest == None then Some x else None

def weave (k: Nat) (xs: List Nat) (ys: List Nat): Option Nat
    decreasing xs.length + ys.length
:=
  match xs, ys with
    | [a, ..restA], [b, ..restB] =>
      if a ≤ b then
        match weave (k + 1) restB restA [decreasing := arithmetic] with
          | None => None
          | Some n => weave k restA restB [decreasing := arithmetic]
      else None
    | _, _ => Some k
";
    with_source(source.to_string(), |session| {
        let expected = [
            ("count.induct", COUNT),
            ("settle.induct", SETTLE),
            ("tally.induct", TALLY),
            ("flag.induct", FLAG),
            ("weave.induct", WEAVE),
        ];
        let wrong: Vec<String> = (expected.iter())
            .filter_map(|(name, want)| {
                let got = generated(session, name);
                (got != *want).then(|| format!("{name}:\n{got}"))
            })
            .collect();
        assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    });
}

/// A lifted `match` on several expressions is split one expression at a
/// time, and each case takes its equation's premises unchanged (SW-5171,
/// docs/proposals/function-induct-scrutinee.md §3): `(e1, e2) = (p1, p2)`
/// for an alternative with a pattern, and for one of catch-alls `(vars) →
/// e1 = p1 → e2 ≠ p2` for each earlier alternative. Whole statements:
/// `three` has three expressions, an alternative whose `_` binds a variable
/// out of order and overlaps an earlier one, and a catch-all with three
/// such premises; `pairs` a nested pattern in one column.
#[test]
fn a_match_on_several_expressions_is_split() {
    let source = "
import Std (Eq, List, Nat, Option)

def bits: List Nat → Option (List Nat)
  | [] => Some []
  | [x, ..rest] =>
    match List.head [x], bits rest with
      | Some b, Some more => Some [b, ..more]
      | _, _ => None

def mixed: List Nat → Option Nat
  | [] => None
  | [x, ..rest] =>
    match mixed rest, x with
      | Some m, Zero => Some m
      | Some m, n => Some (m + n)
      | None, n => Some n

def three: List Nat → Option Nat
  | [] => Some 0
  | [x, ..rest] =>
    match List.head [x], three rest, x with
      | Some b, Some m, Zero => Some (b + m)
      | None, _, Succ k => Some k
      | _, None, _ => None
      | _, _, _ => Some 1

def pairs: List Nat → Option Nat
  | [] => None
  | [x, ..rest] =>
    match rest, pairs rest with
      | [a, b, ..more], Some n => Some (a + b + n)
      | [a], _ => Some a
      | _, None => Some x
      | _, _ => None
";
    with_source(source.to_string(), |session| {
        let expected = [
            ("bits.induct", BITS),
            ("mixed.induct", MIXED),
            ("three.induct", THREE),
            ("pairs.induct", PAIRS),
        ];
        let wrong: Vec<String> = (expected.iter())
            .filter_map(|(name, want)| {
                let got = generated(session, name);
                (got != *want).then(|| format!("{name}:\n{got}"))
            })
            .collect();
        assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    });
}

const BITS: &str = "(motive: List Nat → Option (List Nat) → Prop) → (eq1: motive [] (Some [])) → (eq2Alt1: (x: Nat) → (rest: List Nat) → (b: Nat) → (more: List Nat) → ([x].head, bits rest) = (Some b, Some more) → motive rest (bits rest) → motive [x, ..rest] (Some [b, ..more])) → (eq2Alt2: (x: Nat) → (rest: List Nat) → (∀ (b: Nat) (more: List Nat) => [x].head = Some b → bits rest ≠ Some more) → motive rest (bits rest) → motive [x, ..rest] None) → (x: List Nat) → motive x (bits x)";
const MIXED: &str = "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] None) → (eq2Alt1: (x: Nat) → (rest: List Nat) → (m: Nat) → (mixed rest, x) = (Some m, 0) → motive rest (mixed rest) → motive [x, ..rest] (Some m)) → (eq2Alt2: (x: Nat) → (rest: List Nat) → (m: Nat) → (n: Nat) → (mixed rest, x) = (Some m, n) → n ≠ 0 → motive rest (mixed rest) → motive [x, ..rest] (Some (m + n))) → (eq2Alt3: (x: Nat) → (rest: List Nat) → (n: Nat) → (mixed rest, x) = (None, n) → motive rest (mixed rest) → motive [x, ..rest] (Some n)) → (x: List Nat) → motive x (mixed x)";
const THREE: &str = "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] (Some 0)) → (eq2Alt1: (x: Nat) → (rest: List Nat) → (b: Nat) → (m: Nat) → ([x].head, three rest, x) = (Some b, Some m, 0) → motive rest (three rest) → motive [x, ..rest] (Some (b + m))) → (eq2Alt2: (x: Nat) → (rest: List Nat) → (k: Nat) → (fst: Option Nat) → ([x].head, three rest, x) = (None, fst, Succ k) → motive rest (three rest) → motive [x, ..rest] (Some k)) → (eq2Alt3: (x: Nat) → (rest: List Nat) → (snd: Nat) → (fst: Option Nat) → ([x].head, three rest, x) = (fst, None, snd) → (∀ (k: Nat) => snd = Succ k → fst ≠ None) → motive rest (three rest) → motive [x, ..rest] None) → (eq2Alt4: (x: Nat) → (rest: List Nat) → (∀ (b m: Nat) => x = 0 → [x].head = Some b → three rest ≠ Some m) → (∀ (k: Nat) => x = Succ k → [x].head ≠ None) → three rest ≠ None → motive rest (three rest) → motive [x, ..rest] (Some 1)) → (x: List Nat) → motive x (three x)";
const PAIRS: &str = "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] None) → (eq2Alt1: (x: Nat) → (rest: List Nat) → (a: Nat) → (b: Nat) → (more: List Nat) → (n: Nat) → (rest, pairs rest) = ([a, b, ..more], Some n) → motive rest (pairs rest) → motive [x, ..rest] (Some (a + b + n))) → (eq2Alt2: (x: Nat) → (rest: List Nat) → (a: Nat) → (snd: Option Nat) → (rest, pairs rest) = ([a], snd) → motive rest (pairs rest) → motive [x, ..rest] (Some a)) → (eq2Alt3: (x: Nat) → (rest: List Nat) → (fst: List Nat) → (rest, pairs rest) = (fst, None) → (∀ (a: Nat) => fst ≠ [a]) → motive rest (pairs rest) → motive [x, ..rest] (Some x)) → (eq2Alt4: (x: Nat) → (rest: List Nat) → (∀ (a b: Nat) (more: List Nat) (n: Nat) => rest = [a, b, ..more] → pairs rest ≠ Some n) → (∀ (a: Nat) => rest ≠ [a]) → pairs rest ≠ None → motive rest (pairs rest) → motive [x, ..rest] None) → (x: List Nat) → motive x (pairs x)";

const COUNT: &str = "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] None) → (eq2None: (x: Nat) → (rest: List Nat) → count rest = None → motive rest (count rest) → motive [x, ..rest] (Some x)) → (eq2Some: (x: Nat) → (rest: List Nat) → (n: Nat) → count rest = Some n → motive rest (count rest) → motive [x, ..rest] (Some (n + 1))) → (x: List Nat) → motive x (count x)";
const SETTLE: &str = "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] None) → (eq2IfTrueNone: (head: Nat) → (rest: List Nat) → rest.length < [head, ..rest].length → settle rest = None → motive rest (settle rest) → motive [head, ..rest] None) → (eq2IfTrueSome: (head: Nat) → (rest: List Nat) → rest.length < [head, ..rest].length → (value: Nat) → settle rest = Some value → motive rest (settle rest) → motive [head, ..rest] (settle rest)) → (eq2IfFalse: (head: Nat) → (rest: List Nat) → ¬(rest.length < [head, ..rest].length) → motive [head, ..rest] None) → (xs: List Nat) → motive xs (settle xs)";
const TALLY: &str = "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] None) → (eq2Some: (x: Nat) → (rest: List Nat) → (n: Nat) → tally rest = Some n → motive rest (tally rest) → motive [x, ..rest] (Some (n + x))) → (eq2Alt2: (x: Nat) → (rest: List Nat) → (∀ (n: Nat) => tally rest ≠ Some n) → motive rest (tally rest) → motive [x, ..rest] (tally rest)) → (x: List Nat) → motive x (tally x)";
const FLAG: &str = "(motive: List Nat → Option Nat → Prop) → (eq1: motive [] None) → (eq2IfTrue: (x: Nat) → (rest: List Nat) → (Option.decEq (x y => x.decEq y) (flag rest) None).holds → motive rest (flag rest) → motive [x, ..rest] (Some x)) → (eq2IfFalse: (x: Nat) → (rest: List Nat) → (Option.decEq (x y => x.decEq y) (flag rest) None).holds = False → motive rest (flag rest) → motive [x, ..rest] None) → (x: List Nat) → motive x (flag x)";
const WEAVE: &str = "(motive: Nat → List Nat → List Nat → Option Nat → Prop) → (eq1IfTrueNone: (k: Nat) → (a: Nat) → (restA: List Nat) → (b: Nat) → (restB: List Nat) → a ≤ b → weave (k + 1) restB restA = None → motive (k + 1) restB restA (weave (k + 1) restB restA) → motive k [a, ..restA] [b, ..restB] None) → (eq1IfTrueSome: (k: Nat) → (a: Nat) → (restA: List Nat) → (b: Nat) → (restB: List Nat) → a ≤ b → (n: Nat) → weave (k + 1) restB restA = Some n → motive (k + 1) restB restA (weave (k + 1) restB restA) → motive k restA restB (weave k restA restB) → motive k [a, ..restA] [b, ..restB] (weave k restA restB)) → (eq1IfFalse: (k: Nat) → (a: Nat) → (restA: List Nat) → (b: Nat) → (restB: List Nat) → (a ≤ b) = False → motive k [a, ..restA] [b, ..restB] None) → (eq2: (k: Nat) → (xs: List Nat) → (ys: List Nat) → (∀ (a: Nat) (restA: List Nat) (b: Nat) (restB: List Nat) => xs = [a, ..restA] → ys ≠ [b, ..restB]) → motive k xs ys (Some k)) → (k: Nat) → (xs: List Nat) → (ys: List Nat) → motive k xs ys (weave k xs ys)";

/// Using them: a theorem by each, the motive written out; a note for a
/// definition that isn't recursive, and the name reserved.
#[test]
fn using_them_and_their_names() {
    let used = format!(
        "{SOURCE}\n{}",
        r#"
theorem downGe (n: Nat) (acc: Nat): acc ≤ down n acc :=
  down.induct (n acc r => acc ≤ r)
    (n acc h => arithmetic)
    (n acc h small ih => arithmetic)
    (n acc h small ih => arithmetic)
    n acc

theorem countAboveLe (k: Nat) (xs: List Nat): countAbove k xs ≤ List.length xs :=
  countAbove.induct k (xs r => r ≤ List.length xs)
    arithmetic
    (x xs h ih => arithmetic)
    (x xs h ih => arithmetic)
    xs

theorem firstBigBig (xs: List Nat) (y: Nat): firstBig xs = Some y → Nat.leq 10 y = True :=
  firstBig.induct (xs r => r = Some y → Nat.leq 10 y = True)
    (e => cases)
    (x rest big e => cases)
    (x rest big ih e => ih e)
    xs
"#
    );
    with_source(used, |_| {});
    let wrong = format!(
        "{SOURCE}\n{}",
        r#"
theorem b (n: Nat): double n = double n := double.induct (n r => r = r) n

def Count: List Nat → Nat
  | Nil => 0
  | Cons x xs => Succ (Count xs)

theorem Count.induct: Nat := 0
"#
    );
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            let mut errors = session.load("induct.sw", &wrong).expect_err("they fail");
            errors.retain(|d| d.severity == stitchwort_syntax::Severity::Error);
            let mut codes: Vec<&str> = errors.iter().map(|d| d.code).collect();
            codes.sort_unstable();
            assert_eq!(codes, ["E-DUPLICATE", "E-UNKNOWN-NAME"], "{errors:#?}");
            let find = |code: &str| errors.iter().find(|d| d.code == code).unwrap();
            let duplicate = find("E-DUPLICATE");
            assert!(
                duplicate.message.contains("functional induction"),
                "{duplicate:#?}"
            );
            let unknown = find("E-UNKNOWN-NAME");
            assert!(
                unknown
                    .notes
                    .iter()
                    .any(|n| n.contains("doesn't call itself")),
                "{unknown:#?}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A theorem that calls itself (here, as a walk's proof does) has no `induct`, and no skip row says so:
/// `E-NO-EQUATION` for it names the theorem flag.
#[test]
fn a_recursive_theorem_has_no_induct_and_no_skip_row() {
    let source = "namespace T\n\n\
        import Std (Parse, Nat, Option)\n\n\
        def Mine (p: () → {Parse Nat} a) (post: a → Prop): Prop := (p, post) = (p, post)\n\n\
        @[walk.done]\n\
        theorem mineDone ∀ [x: a] [holds: a → Prop]: Mine (() => x) holds := byComputing\n\n\
        @[walk.weaken]\n\
        theorem mineWeaken ∀ [p: () → {Parse Nat} a] [holds weaker: a → Prop] \
        (m: Mine p holds): Mine p weaker := byComputing\n\n\
        @[walk.bind]\n\
        theorem mineThen ∀ [p: () → {Parse Nat} a] [j: a → {Parse Nat} Nat] \
        [first: a → Prop] [holds: Nat → Prop] (firstMine: Mine p first)\n    \
        (rest: ∀ (v: a) => first v → Mine (() => j v) holds):\n    \
        Mine (() => j (p())) holds := byComputing\n\n\
        def look(): {Parse Nat} Option Nat := Parse.next (n => True)\n\n\
        @[walk]\n\
        theorem mineLook: Mine (() => look()) ((v: Option Nat) => True) := byComputing\n\n\
        def loop (fuel: Nat): {Parse Nat} Nat :=\n  match fuel with\n    | 0 => 0\n    \
        | Succ k =>\n      let first := look()\n      loop k\n\n\
        theorem mineLoop (fuel: Nat): Mine (() => loop fuel) (n => True) :=\n  \
        byWalking [mineLoop]\n\n\
        theorem uses (fuel: Nat): Mine (() => loop fuel) (n => True) :=\n  \
        mineLoop.induct (fuel r => r = r) fuel\n";
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            let errors = session.load("t.sw", source).expect_err("it fails");
            let message = format!("{errors:#?}");
            assert!(message.contains("a theorem has no `induct`"), "{message}");
            let g = &session.elab.ev();
            let rows: Vec<_> = (session.elab.equation_skips().iter())
                .filter(|(id, _, _)| &**g.def(*id).name() == "T.mineLoop")
                .collect();
            assert!(rows.is_empty(), "{rows:?}");
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Every `f.induct` of the library, made (as `search` makes them): how
/// many, and why the others weren't. None is refused by the kernel. Slow
/// (every library file is loaded): `--run-ignored`.
#[test]
#[ignore]
fn the_librarys_inducts() {
    std::thread::Builder::new()
        .stack_size(BIG_STACK)
        .spawn(|| {
            let mut session = Session::eager_for_stack(BIG_STACK);
            session.elab.generate_deferred_equations().unwrap();
            report(&session, |_| true);
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A project's `f.induct`s, for the project `INDUCT_PROJECT` names
/// (relative to the repository's root; `aoc` if unset). Slow:
/// `--run-ignored`.
#[test]
#[ignore]
fn a_projects_inducts() {
    std::thread::Builder::new()
        .stack_size(BIG_STACK)
        .spawn(|| {
            let project = std::env::var("INDUCT_PROJECT").unwrap_or_else(|_| "aoc".to_string());
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join(&project);
            let name = root.file_name().unwrap().to_string_lossy().to_string();
            let files = stitchwort_driver::project::DiskFiles { root };
            let mut session = Session::eager_for_stack(BIG_STACK);
            let target = stitchwort_driver::project::Target::Everything;
            if let Err(errors) = session.load_project(&files, &name, &target) {
                panic!("{project} doesn't load: {errors:#?}");
            }
            report(&session, |d| !d.path().starts_with("Std."));
        })
        .unwrap()
        .join()
        .unwrap();
}

/// How many `f.induct`s of the definitions `own` picks were made, and why
/// the others weren't; none refused by the kernel.
fn report(session: &Session, own: impl Fn(&stitchwort_core::globals::Def) -> bool) {
    let g = &session.elab.ev();
    let made = (g.env.defs().iter())
        .filter(|d| own(d) && d.theorem() && stitchwort_elab::is_function_induct(g, d.name()))
        .count();
    eprintln!("made {made} `f.induct`");
    let mut reasons: std::collections::BTreeMap<String, Vec<String>> = Default::default();
    for (id, s, why) in session.elab.equation_skips() {
        if s == "induct" && own(&g.env.defs()[id.0]) {
            reasons
                .entry(why.clone())
                .or_default()
                .push(g.env.defs()[id.0].name().to_string());
        }
    }
    for (why, names) in &reasons {
        eprintln!("{} skipped: {why}\n    {}", names.len(), names.join(" "));
    }
    let refused: Vec<&String> = reasons
        .iter()
        .filter(|(why, _)| why.contains("kernel refused"))
        .flat_map(|(_, n)| n)
        .collect();
    assert!(refused.is_empty(), "refused by the kernel: {refused:?}");
}
