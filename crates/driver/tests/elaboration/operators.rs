//! Operators through dictionaries (docs/proposals/interfaces.md §5.13,
//! §5.16, stage 5): what the examples can't show. The elaborated terms of
//! `+`, `if x < y` and `auto` proofs of `x < y` on `Nat` and `Int` are
//! today's (golden terms); building them directly (the bootstrap phase's
//! primitive lowering, D187) gives the same terms as finding and projecting
//! the dictionary; and §5.16's four cases.

use stitchwort_core::{Icit, Term};
use stitchwort_driver::driver::Session;

/// Loads `source` (with `+ * < <=` on `Nat` and `Int` always going through
/// their dictionaries if `uniform`): the session.
fn load(source: &str, uniform: bool) -> Session {
    let mut session = Session::new();
    session.elab.options.uniform_operators = uniform;
    if let Err(errors) = session.load("test.sw", source) {
        panic!("{errors:#?}");
    }
    session
}

/// The body of the definition called `name`, printed raw: every
/// application and argument, with definitions by name and variables by
/// index, so that two terms print the same only if they're the same.
fn body(session: &Session, name: &str) -> String {
    let g = &session.elab.ev();
    let def = g
        .env
        .defs()
        .iter()
        .find(|d| &**d.name() == name)
        .unwrap_or_else(|| panic!("no `{name}`"));
    raw(g, def.body().expect("a body"))
}

fn raw(g: &stitchwort_core::Ev, t: &Term) -> String {
    match t {
        Term::Loc(_, t) => raw(g, t),
        Term::Var(i) => format!("#{i}"),
        Term::Def(id) => g.def(*id).path().to_string(),
        Term::Nat(k) => k.to_string(),
        Term::Lam(_, icit, body, _) => format!("(fun {}{})", mark(*icit), raw(g, body)),
        Term::App(f, a, icit) => format!("({} {}{})", raw(g, f), mark(*icit), raw(g, a)),
        Term::Ctor(d, c, args) => {
            let name = &g.data(*d).ctors()[*c].name;
            let args: Vec<String> = args.iter().map(|a| raw(g, a)).collect();
            format!("({name} {})", args.join(" "))
        }
        Term::Data(d, args) => {
            let args: Vec<String> = args.iter().map(|a| raw(g, a)).collect();
            format!("({} {})", g.data(*d).path(), args.join(" "))
        }
        Term::Ann(t, ty) => format!("({} : {})", raw(g, t), raw(g, ty)),
        Term::Pi(_, icit, a, b, _) => format!("({}{} -> {})", mark(*icit), raw(g, a), raw(g, b)),
        Term::Eq(_, a, b) => format!("({} = {})", raw(g, a), raw(g, b)),
        Term::Let(_, _, v, b, _, _) => format!("(let {} in {})", raw(g, v), raw(g, b)),
        other => format!("{other:?}"),
    }
}

fn mark(icit: Icit) -> &'static str {
    match icit {
        Icit::Explicit => "",
        Icit::Implicit => "implicit ",
        Icit::Auto => "auto ",
    }
}

const SAMPLE: &str = "\
import Std (Nat)
def addNat (x: Nat) (y: Nat): Nat := x + y * 2
def addInt (x: Int) (y: Int): Int := x + y * 2
def leastNat (x: Nat) (y: Nat): Nat := if x < y then x else y
def leastInt (x: Int) (y: Int): Int := if x <= y then x else y
def leNat (x: Nat) (y: Nat): Bool := x <= y
def provedNat (x: Nat) (y: Nat) [auto ok: x < y]: Nat := y - x
def useNat: Nat := provedNat 1 2
def provedInt (x: Int) (y: Int) [auto ok: x < y]: Int := y - x
def useInt: Int := provedInt 1 2
theorem lawNat (x: Nat) (y: Nat): x + y = y + x := Nat.addComm x y
def withOrd [auto ord: Ord Nat] (x: Nat) (y: Nat): Nat := if x < y then x + y else x * y
def fromHypothesis (x: Nat) (y: Nat) (h: x < y): Nat := provedNat x y
def fromIf (x: Int) (y: Int): Int := if h: x < y then provedInt x y else 0
def before [auto ord: Ord a] (x: a) (y: a): Bool := if x < y then True else False
def beforeNat [auto ord: Ord Nat] (x: Nat) (y: Nat): Bool := if x < y then True else False
def Below [auto ord: Ord a] (x: a) (y: a): Prop := x < y
def below [auto ord: Ord a] (x: a) (y: a): Bool := if Below x y then True else False
def least (x: Nat) (y: Nat): Nat := if x < y then x else y
def textBefore (x: Text) (y: Text): Bool := if x < y then True else False
def subNat (x: Nat) (y: Nat): Nat := x - y + x
def subInt (x: Int) (y: Int): Int := x - y * 2
def withSub [auto sub: Sub Nat] (x: Nat) (y: Nat): Nat := x - y
def withAdd [auto add: Add Int] (x: Int) (y: Int): Int := x - y
def negInt (x: Int) (y: Int): Int := -x + y
def withNeg [auto neg: Neg Int] (x: Int): Int := -x
def negWithSub [auto sub: Sub Int] (x: Int): Int := -x
";

const NAMES: [&str; 26] = [
    "addNat",
    "addInt",
    "leastNat",
    "leastInt",
    "leNat",
    "provedNat",
    "useNat",
    "provedInt",
    "useInt",
    "lawNat",
    "withOrd",
    "fromHypothesis",
    "fromIf",
    "before",
    "beforeNat",
    "Below",
    "below",
    "least",
    "textBefore",
    "subNat",
    "subInt",
    "withSub",
    "withAdd",
    "negInt",
    "withNeg",
    "negWithSub",
];

/// The terms on `Nat` and `Int`: `+` and `*` are the built-in operations,
/// and an `auto` proof of `x < y` is `Refl` for numbers, the hypothesis or
/// the `if`'s proof otherwise. Every `if` on a comparison is a
/// `Decidable.elim` on the relation (`Nat.LessThan`, `Int.LessEq`) with the
/// type's own decider (`Nat.decLessThan`, `Int.decLessEq`), whether or not a
/// branch uses the proof (`fromIf` does).
#[test]
fn golden_terms_on_nat_and_int() {
    let session = load(SAMPLE, false);
    let golden = [
        (
            "addNat",
            "(fun (fun ((Std.Nat.add #1) ((Std.Nat.mul #0) 2))))",
        ),
        (
            "addInt",
            "(fun (fun ((Std.Int.add #1) ((Std.Int.mul #0) (OfNat 2)))))",
        ),
        (
            "leastNat",
            "(fun (fun (((((Std.Decidable.elim implicit ((Std.Nat.LessThan #1) #0)) implicit \
             (Std.Nat )) ((Std.Nat.decLessThan #1) #0)) (fun #2)) (fun #1))))",
        ),
        (
            "leastInt",
            "(fun (fun (((((Std.Decidable.elim implicit ((Std.Int.LessEq #1) #0)) implicit \
             (Std.Int )) ((Std.Int.decLessEq #1) #0)) (fun #2)) (fun #1))))",
        ),
        ("leNat", "(fun (fun ((Std.Nat.leq #1) #0)))"),
        // `-` goes through `Sub`, whose `Nat` and `Int` instances hold the
        // built-in subtractions (docs/proposals/subtraction.md §3.1).
        (
            "subNat",
            "(fun (fun ((Std.Nat.add ((Std.Nat.sub #1) #0)) #1)))",
        ),
        (
            "subInt",
            "(fun (fun ((Std.Int.sub #1) ((Std.Int.mul #0) (OfNat 2)))))",
        ),
        ("withAdd", "(fun auto (fun (fun ((Std.Int.sub #1) #0))))"),
        // Prefix `-` goes through `Neg`, whose `Int` instance holds
        // `Int.neg` (§3.2); a dictionary of another interface in scope
        // doesn't change that.
        ("negInt", "(fun (fun ((Std.Int.add (Std.Int.neg #1)) #0)))"),
        ("negWithSub", "(fun auto (fun (Std.Int.neg #0)))"),
        // `auto`'s proofs from the decisions: `Decidable.sound` is a proof, so
        // its call stays a call (rule F, SW-4674); it unfolded to `Refl`
        // before.
        (
            "useNat",
            "(((Main.provedNat 1) 2) auto (((Std.Decidable.sound implicit ((True ) = (True ))) \
             (%mk (True ) (fun Refl) (fun Refl))) Refl))",
        ),
        (
            "useInt",
            "(((Main.provedInt (OfNat 1)) (OfNat 2)) auto (((Std.Decidable.sound implicit \
             ((True ) = (True ))) (%mk (True ) (fun Refl) (fun Refl))) Refl))",
        ),
        ("lawNat", "(fun (fun ((Std.Nat.addComm #1) #0)))"),
        (
            "fromHypothesis",
            "(fun (fun (fun (((Main.provedNat #2) #1) auto #0))))",
        ),
        (
            "fromIf",
            "(fun (fun (((((Std.Decidable.elim implicit ((Std.Int.LessThan #1) #0)) implicit \
             (Std.Int )) ((Std.Int.decLessThan #1) #0)) (fun (((Main.provedInt #2) #1) auto \
             #0))) (fun (OfNat 0)))))",
        ),
    ];
    for (name, expected) in golden {
        assert_eq!(body(&session, name), expected, "{name}");
    }
}

/// D187: building `+ * < <=` on `Nat` and `Int` directly (as the bootstrap
/// phase does, and as later code does when no dictionary of the interface is
/// in scope) gives the same terms as finding the dictionary and projecting
/// its field.
#[test]
fn primitive_and_uniform_lowering_agree() {
    let primitive = load(SAMPLE, false);
    let uniform = load(SAMPLE, true);
    for name in NAMES {
        assert_eq!(body(&primitive, name), body(&uniform, name), "{name}");
    }
}

/// The names of the folders in `dir`, in order.
fn sorted_dirs(dir: &std::path::Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|entry| entry.unwrap())
        .filter(|entry| entry.path().is_dir())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}

/// The same on a larger sample: the library files the AoC project uses,
/// and the project, loaded both ways, give every definition the same hash.
/// The whole project in the all tier; in the others a fixed sample of its
/// days ([`tier_sample_by`]), with what they use (`Aoc.Common`, the library).
/// On a 16 MiB stack, as the CLI and the other tests that load the project
/// check it: day 22's `part1Correct` recurses more deeply than a default
/// (2 MiB) session allows.
#[test]
fn primitive_and_uniform_lowering_agree_on_the_library_and_aoc() {
    use stitchwort_core::hash::def_hash;
    use stitchwort_driver::driver::{par_map, tier_sample_by};
    use stitchwort_driver::project::{DiskFiles, Target};
    const STACK: usize = 16 * 1024 * 1024;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let mut days = Vec::new();
    for year in sorted_dirs(&root.join("src/Aoc")) {
        let Some(year) = year.strip_prefix("Year") else {
            continue;
        };
        for day in sorted_dirs(&root.join(format!("src/Aoc/Year{year}"))) {
            days.push(format!("Aoc.Year{year}.{day}"));
        }
    }
    assert!(days.len() > 50, "{} days", days.len());
    let all = days.len();
    let sample = tier_sample_by(days, 8, |day| day.as_str());
    let target = if sample.len() == all {
        Target::Everything
    } else {
        Target::Subtrees(sample)
    };
    let hashes = |uniform: bool| {
        let mut session = Session::for_stack(STACK);
        session.elab.options.uniform_operators = uniform;
        let files = DiskFiles { root: root.clone() };
        if let Err(errors) = session.load_project(&files, "aoc", &target) {
            panic!("aoc doesn't load: {errors:#?}");
        }
        let g = &session.elab.ev();
        let mut out = std::collections::BTreeMap::new();
        for (i, def) in g.env.defs().iter().enumerate() {
            let h = def_hash(g, stitchwort_core::DefId(i))
                .unwrap()
                .map(|h| h.hex());
            out.insert(def.path().to_string(), h);
        }
        out
    };
    let [primitive, uniform]: [_; 2] = par_map(STACK, &[false, true], |&u| hashes(u))
        .try_into()
        .unwrap();
    assert!(primitive.len() > 500, "{} definitions", primitive.len());
    assert_eq!(primitive.len(), uniform.len());
    for (name, h) in &primitive {
        assert_eq!(Some(h), uniform.get(name), "{name}");
    }
}

/// §5.16's acceptance cases, by the terms: a generic `if x < y` is a
/// `Decidable.elim` on the relation, decided by `Ord.decLessThan` from the
/// same dictionary, `ord` (step 2); a predicate behind a definition is
/// unfolded and decided the same way (step 5, then 2); `beforeNat`, given
/// `Nat.descending` by name, decides with its dictionary's decider, not
/// `Nat.decLessThan` (so it agrees with `before`: `examples/accept/operators.sw`
/// runs both); and a concrete `Nat` conditional is decided by
/// `Nat.decLessThan` (`golden_terms_on_nat_and_int`'s `leastNat`).
#[test]
fn relation_deciders_come_from_the_same_dictionary() {
    let session = load(SAMPLE, false);
    let decided = |name: &str| body(&session, name);
    assert_eq!(
        decided("before"),
        "(fun implicit (fun auto (fun (fun (((((Std.Decidable.elim implicit \
         ((((Std.Ord.lessThan implicit #3) auto #2) #1) #0)) implicit (Std.Bool )) \
         ((((Std.Ord.decLessThan implicit #3) auto #2) #1) #0)) (fun (True ))) (fun (False \
         )))))))"
    );
    assert_eq!(
        decided("below"),
        "(fun implicit (fun auto (fun (fun (((((Std.Decidable.elim implicit \
         ((((Main.Below implicit #3) auto #2) #1) #0)) implicit (Std.Bool )) \
         ((((Std.Ord.decLessThan implicit #3) auto #2) #1) #0)) (fun (True ))) (fun (False \
         )))))))"
    );
    assert_eq!(
        decided("beforeNat"),
        "(fun auto (fun (fun (((((Std.Decidable.elim implicit \
         ((((Std.Ord.lessThan implicit (Std.Nat )) auto #2) #1) #0)) implicit (Std.Bool )) \
         ((((Std.Ord.decLessThan implicit (Std.Nat )) auto #2) #1) #0)) (fun (True ))) (fun \
         (False ))))))"
    );
    assert_eq!(decided("least"), decided("leastNat"));
    // A global instance whose relation is a lambda isn't projected; its
    // decider comes from the same dictionary, by name, as written.
    assert_eq!(
        decided("textBefore"),
        "(fun (fun (((((Std.Decidable.elim implicit \
         ((((Std.Ord.lessThan implicit (Std.Text )) auto Std.Text.instOrd) #1) #0)) implicit \
         (Std.Bool )) ((((Std.Ord.decLessThan implicit (Std.Text )) auto Std.Text.instOrd) #1) \
         #0)) (fun (True ))) (fun (False )))))"
    );
    // With a dictionary of `Ord Nat` in scope, `<` uses it; `+` and `*`
    // still find the library's `Add` and `Mul`, projected.
    assert_eq!(
        decided("withOrd"),
        "(fun auto (fun (fun (((((Std.Decidable.elim implicit \
         ((((Std.Ord.lessThan implicit (Std.Nat )) auto #2) #1) #0)) implicit (Std.Nat )) \
         ((((Std.Ord.decLessThan implicit (Std.Nat )) auto #2) #1) #0)) (fun ((Std.Nat.add \
         #2) #1))) (fun ((Std.Nat.mul #2) #1))))))"
    );
}

/// A user's instance is projected like the library's: `p + q` on `Point`
/// is `Point.add p q`, and generic code keeps the method.
#[test]
fn a_users_instance_is_projected() {
    let source = "\
import Std (Int)
type Point = { x: Int, y: Int }
def Point.add (p: Point) (q: Point): Point := { x = p.x + q.x, y = p.y + q.y }
theorem Point.zeroAdd: (p: Point) -> Point.add { x = 0, y = 0 } p = p
  | { x, y } => rewrite Int.zeroAdd x, Int.zeroAdd y then byComputing
theorem Point.assoc (p: Point) (q: Point) (r: Point): Point.add (Point.add p q) r = Point.add p (Point.add q r) :=
  rewrite Int.addAssoc p.x q.x r.x, Int.addAssoc p.y q.y r.y then byComputing
theorem Point.comm (p: Point) (q: Point): Point.add p q = Point.add q p :=
  rewrite Int.addComm p.x q.x, Int.addComm p.y q.y then byComputing
instance Point.instAdd: Add Point :=
  { zero = { x = 0, y = 0 }, add = Point.add, zeroAdd = Point.zeroAdd, assoc = Point.assoc, comm = Point.comm }
def plus (p: Point) (q: Point): Point := p + q
def twice [auto add: Add a] (x: a): a := x + x
";
    let session = load(source, false);
    assert_eq!(
        body(&session, "plus"),
        "(fun (fun ((Main.Point.add #1) #0)))"
    );
    assert_eq!(
        body(&session, "twice"),
        "(fun implicit (fun auto (fun ((((Std.Add.add implicit #2) auto #1) #0) #0))))"
    );
}

/// `-` on a user's type is its `Sub` instance's field, projected, and
/// generic code keeps the method; the `+` beside it finds `Add` through
/// the `Sub` dictionary's parent.
#[test]
fn a_users_sub_instance_is_projected() {
    let source = "\
import Std (Int)
type Point = { x: Int, y: Int }
def Point.add (p: Point) (q: Point): Point := { x = p.x + q.x, y = p.y + q.y }
def Point.minus (p: Point) (q: Point): Point := { x = p.x - q.x, y = p.y - q.y }
theorem Point.zeroAdd: (p: Point) -> Point.add { x = 0, y = 0 } p = p
  | { x, y } => rewrite Int.zeroAdd x, Int.zeroAdd y then byComputing
theorem Point.assoc (p: Point) (q: Point) (r: Point): Point.add (Point.add p q) r = Point.add p (Point.add q r) :=
  rewrite Int.addAssoc p.x q.x r.x, Int.addAssoc p.y q.y r.y then byComputing
theorem Point.comm (p: Point) (q: Point): Point.add p q = Point.add q p :=
  rewrite Int.addComm p.x q.x, Int.addComm p.y q.y then byComputing
theorem Point.addSub: (p: Point) -> (q: Point) -> Point.minus (Point.add p q) q = p
  | { x, y }, q => rewrite Int.addSub x q.x, Int.addSub y q.y then byComputing
instance Point.instAdd: Add Point :=
  { zero = { x = 0, y = 0 }, add = Point.add, zeroAdd = Point.zeroAdd, assoc = Point.assoc, comm = Point.comm }
instance Point.instSub: Sub Point := { add = Point.instAdd, sub = Point.minus, addSub = Point.addSub }
def minus (p: Point) (q: Point): Point := p - q
def gap [auto sub: Sub a] (x: a) (y: a): a := x - y
def back [auto sub: Sub a] (x: a) (y: a): a := x + y - y
";
    for uniform in [false, true] {
        let session = load(source, uniform);
        assert_eq!(
            body(&session, "minus"),
            "(fun (fun ((Main.Point.minus #1) #0)))"
        );
        assert_eq!(
            body(&session, "gap"),
            "(fun implicit (fun auto (fun (fun ((((Std.Sub.sub implicit #3) auto #2) #1) #0)))))"
        );
        assert_eq!(
            body(&session, "back"),
            "(fun implicit (fun auto (fun (fun ((((Std.Sub.sub implicit #3) auto #2) \
             ((((Std.Add.add implicit #3) auto ((Std.Sub.%add implicit #3) #2)) #1) #0)) #0)))))"
        );
    }
}

/// Prefix `-` on a user's type is its `Neg` instance's field, projected,
/// and generic code keeps the method; the binary `-` beside it finds `Sub`
/// through the `Neg` dictionary's parent. A `Float`'s is the primitive.
#[test]
fn a_users_neg_instance_is_projected() {
    let source = "\
import Std (Float, Int)
type Point = { x: Int, y: Int }
def Point.add (p: Point) (q: Point): Point := { x = p.x + q.x, y = p.y + q.y }
def Point.minus (p: Point) (q: Point): Point := { x = p.x - q.x, y = p.y - q.y }
def Point.negate (p: Point): Point := { x = -p.x, y = -p.y }
theorem Point.zeroAdd: (p: Point) -> Point.add { x = 0, y = 0 } p = p
  | { x, y } => rewrite Int.zeroAdd x, Int.zeroAdd y then byComputing
theorem Point.assoc (p: Point) (q: Point) (r: Point): Point.add (Point.add p q) r = Point.add p (Point.add q r) :=
  rewrite Int.addAssoc p.x q.x r.x, Int.addAssoc p.y q.y r.y then byComputing
theorem Point.comm (p: Point) (q: Point): Point.add p q = Point.add q p :=
  rewrite Int.addComm p.x q.x, Int.addComm p.y q.y then byComputing
theorem Point.addSub: (p: Point) -> (q: Point) -> Point.minus (Point.add p q) q = p
  | { x, y }, q => rewrite Int.addSub x q.x, Int.addSub y q.y then byComputing
theorem Point.addNeg (p: Point): Point.add p (Point.negate p) = { x = 0, y = 0 } :=
  rewrite Int.addNeg p.x, Int.addNeg p.y then byComputing
instance Point.instAdd: Add Point :=
  { zero = { x = 0, y = 0 }, add = Point.add, zeroAdd = Point.zeroAdd, assoc = Point.assoc, comm = Point.comm }
instance Point.instSub: Sub Point := { add = Point.instAdd, sub = Point.minus, addSub = Point.addSub }
instance Point.instNeg: Neg Point := { sub = Point.instSub, neg = Point.negate, addNeg = Point.addNeg }
def negate (p: Point): Point := -p
def towards (p: Point) (q: Point): Point := p + -q
def opposite [auto neg: Neg a] (x: a): a := -x
def away [auto neg: Neg a] (x: a) (y: a): a := x - -y
def negFloat (x: Float): Float := -x
";
    for uniform in [false, true] {
        let session = load(source, uniform);
        assert_eq!(body(&session, "negate"), "(fun (Main.Point.negate #0))");
        assert_eq!(
            body(&session, "towards"),
            "(fun (fun ((Main.Point.add #1) (Main.Point.negate #0))))"
        );
        assert_eq!(
            body(&session, "opposite"),
            "(fun implicit (fun auto (fun (((Std.Neg.neg implicit #2) auto #1) #0))))"
        );
        assert_eq!(
            body(&session, "away"),
            "(fun implicit (fun auto (fun (fun ((((Std.Sub.sub implicit #3) auto ((Std.Neg.%sub implicit #3) #2)) #1) \
             (((Std.Neg.neg implicit #3) auto #2) #0))))))"
        );
        assert_eq!(body(&session, "negFloat"), "(fun (Std.Float.neg #0))");
    }
}

/// The direct lowering on `Nat` and `Int` (stage 5, item 3) is skipped
/// whenever a dictionary of the operator's interface is in scope, even one
/// whose type isn't settled yet (`d: Add ?t`, fixed only by a later use) or
/// whose own value still has a dictionary to find (`pick`'s): then `+`
/// resolves by §5.5, which waits for `?t` and chooses `d`, as uniform
/// lowering does. It never falls back to `Nat.add` while a local
/// dictionary could match.
#[test]
fn a_local_dictionary_not_yet_settled_is_used() {
    let source = "\
import Std (Nat)
def other: Add Nat := Nat.instAdd
def pick [auto add: Add a]: Add a := add

def later (x: Nat): Nat :=
  let k := (d: Add _) => x + x
  k other

def pending (x: Nat): Nat :=
  let d: Add Nat := pick
  x + x
";
    let (direct, uniform) = (load(source, false), load(source, true));
    for name in ["later", "pending"] {
        let term = body(&direct, name);
        assert_eq!(term, body(&uniform, name), "{name}");
        assert!(
            term.contains("Std.Add.add implicit (Std.Nat )) auto #"),
            "{name}: {term}"
        );
        assert!(!term.contains("Std.Nat.add"), "{name}: {term}");
    }
    // In `later`, `?t` is fixed only by `k other`: without it, `+` can't
    // tell whether `d` is the dictionary to use.
    let mut session = Session::new();
    let errors = session
        .load(
            "test.sw",
            "def never (x: Nat): Nat :=\n  let k := (d: Add _) => x + x\n  0\n",
        )
        .expect_err("`?t` is never fixed");
    let codes: Vec<&str> = errors.iter().map(|e| e.code).collect();
    assert_eq!(codes, ["E-INSTANCE-STUCK"]);
}
