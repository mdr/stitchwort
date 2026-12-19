//! Interfaces and instances (docs/proposals/interfaces.md, stage 1): what
//! the examples can't show. That finding an instance waits where §5.5 says
//! it must (the examples only show the answer it then gets), the step
//! budget (§5.5 step 7, D182), and the `instance` marker in the hash (§9.3).
//! The surface behaviour is in `examples/accept/interfaces*.sw` and the
//! `instance-*` and `interface-*` rejects.

use stitchwort_core::hash::def_hash;
use stitchwort_driver::driver::Session;

/// Loads `source`, with the instance step budget `budget` (`None`: the
/// default): the error codes, and how often finding an instance waited.
fn load(budget: Option<usize>, source: &str) -> (Vec<&'static str>, usize) {
    let mut session = Session::new();
    session.elab.options.instance_budget = budget;
    let codes = match session.load("test.sw", source) {
        Ok(_) => Vec::new(),
        Err(errors) => errors.iter().map(|e| e.code).collect(),
    };
    (codes, session.elab.session.instance_waits.get())
}

const PRETTY: &str = "\
interface HasZero (a: Type) =
  { zero: a }

instance HasZero.instNat: HasZero Nat :=
  { zero = 0 }

interface Pretty (a: Type) =
  { pretty: a -> Text }

type W (n: Nat) =
  | MkW

instance W.instPretty: Pretty (W n) :=
  { pretty = w => \"global\" }

def makePretty [auto z: HasZero Nat]: Pretty (W (HasZero.zero [hasZero := z])) :=
  { pretty = w => \"local\" }
";

/// The re-review's example: with `HasZero Nat` found first, the local `o`
/// matches at once; with `Pretty (W 0)` tried first, testing `o` is blocked
/// on the unknown `HasZero Nat`, so it waits, and `o` is chosen then. The
/// tests check `o` is chosen both ways.
#[test]
fn a_candidate_blocked_on_an_unknown_waits() {
    let zero_first = format!(
        "{PRETTY}
def zeroFirst: Text :=
  let o: Pretty (W (HasZero.zero [hasZero := _])) := makePretty
  Pretty.pretty [a := W 0] MkW

test \"zero first\" := zeroFirst == \"local\"
"
    );
    assert_eq!(load(None, &zero_first), (vec![], 0));
    let goal_first = format!(
        "{PRETTY}
def goalFirst: Text :=
  ((o: Pretty (W (HasZero.zero [hasZero := _]))) => Pretty.pretty [a := W 0] MkW) makePretty

test \"goal first\" := goalFirst == \"local\"
"
    );
    assert_eq!(load(None, &goal_first), (vec![], 1));
}

/// Two dictionaries in scope whose values depend on unknowns found later:
/// comparing them waits, then they're merged. The `0` is annotated and the
/// equations are proved by `itself`, not `byComputing`, so that only the comparison
/// waits: an inferred literal waits for its type, and `byComputing` as an argument
/// is checked after its call's own instances are found (postponement stage
/// 7), which would solve the unknowns before the goal is tried.
#[test]
fn a_comparison_blocked_on_an_unknown_waits() {
    let source = format!(
        "{PRETTY}
instance Pretty.instNat: Pretty Nat :=
  {{ pretty = n => \"global\" }}

def build [auto z: HasZero Nat]: Pretty Nat :=
  {{ pretty = n => if n == HasZero.zero [hasZero := z] then \"zero\" else \"local\" }}

def same (p: Pretty Nat) (q: Pretty Nat) (e: p = q): Text := \"\"

theorem itself (p: Pretty Nat): p = p := byComputing

def mergedLater: Text :=
  let o1: Pretty Nat := build [z := _]
  let o2: Pretty Nat := build [z := _]
  Pretty.pretty (0: Nat) ++ same o1 build (itself _) ++ same o2 build (itself _)
"
    );
    assert_eq!(load(None, &source), (vec![], 1));
}

/// A dictionary in the head equated with an unknown that has its own
/// obligation isn't a solution: it waits for that one.
#[test]
fn a_head_dictionary_equated_with_an_unknown_waits() {
    let source = "\
import Std (Nat)

interface Ordered (a: Type) =
  { less: a -> a -> Bool }

interface Pretty (a: Type) =
  { pretty: a -> Text }

instance Ordered.instNat: Ordered Nat :=
  { less = m n => Nat.leq (m + 1) n }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => \"n\" }

type Box (k: Type) (o: Ordered k) =
  | MkBox (item: k)

instance Box.instPretty [auto p: Pretty k]: Pretty (Box k o) :=
  { pretty = b => \"box\" }

def box [auto ord: Ordered k] (x: k): Box k ord := MkBox x

def shown: Text := Pretty.pretty (box (3: Nat))
";
    assert_eq!(load(None, source), (vec![], 1));
}

const DEEP: &str = "\
interface Same (a: Type) =
  { same: a -> a -> Bool }

instance Same.instNat: Same Nat :=
  { same = m n => m == n }

instance Same.instList [auto s: Same a]: Same (List a) :=
  { same = xs ys => True }

def deep: List (List (List (List (List (List (List (List (List (List (List (List Nat))))))))))) :=
  []

def check: Bool := Same.same deep deep
";

/// No depth limit: twelve deep is fine. But there is a budget of steps, and
/// running out says resolution stopped, not that there's no instance.
#[test]
fn the_step_budget_stops_resolution() {
    assert_eq!(load(None, DEEP), (vec![], 0));
    assert_eq!(load(Some(5), DEEP).0, vec!["E-INSTANCE-BUDGET"]);
}

/// Deriving `==` looks for an instance for each field's type: running out of
/// the budget there is reported, not read as "no instance" (which would
/// leave the type without `==` for a reason that is only a limit; SW-1933).
#[test]
fn the_budget_running_out_in_a_derive_is_reported() {
    let source = "\
type Wrap =
  | MkWrap (xs: List (List (List (List Nat))))
";
    assert_eq!(load(None, source).0, Vec::<&str>::new());
    assert_eq!(load(Some(2), source).0, vec!["E-INSTANCE-BUDGET"]);
}

/// The budget is for the whole tree of an obligation, across the rounds it
/// waits: retrying doesn't refill it.
#[test]
fn the_budget_lasts_across_retries() {
    // `Pretty (Box Nat ?ord)` waits once (two steps for the round) and
    // then finds its instance and the element's. The `3` is annotated: an
    // inferred literal waits for its type (postponement stage 7), and the
    // rounds `Ordered ?k` waits for it spend steps too.
    let source = "\
import Std (Nat)

interface Ordered (a: Type) =
  { less: a -> a -> Bool }

interface Pretty (a: Type) =
  { pretty: a -> Text }

instance Ordered.instNat: Ordered Nat :=
  { less = m n => True }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => \"n\" }

type Box (k: Type) (o: Ordered k) =
  | MkBox (item: k)

instance Box.instPretty [auto p: Pretty k]: Pretty (Box k o) :=
  { pretty = b => \"box\" }

def box [auto ord: Ordered k] (x: k): Box k ord := MkBox x

def shown: Text := Pretty.pretty (box (3: Nat))
";
    assert_eq!(load(Some(3), source).0, Vec::<&str>::new());
    assert_eq!(load(Some(2), source).0, vec!["E-INSTANCE-BUDGET"]);
}

/// The `instance` marker is part of a definition's hash; nothing else
/// changes.
#[test]
fn the_instance_marker_is_hashed() {
    let hash = |keyword: &str| {
        let source = format!(
            "interface Pretty (a: Type) =\n  {{ pretty: a -> Text }}\n\n\
             {keyword} Pretty.instNat: Pretty Nat :=\n  {{ pretty = n => \"n\" }}\n"
        );
        let mut session = Session::new();
        session.load("test.sw", &source).expect("loads");
        let id = session.elab.lookup_def("Pretty.instNat").expect("defined");
        def_hash(&session.elab.ev(), id)
            .expect("in budget")
            .expect("final")
    };
    assert_ne!(hash("instance"), hash("def"));
}

/// A type's `auto` parameter (stage 4, §7.5) equated by matching with an
/// unknown that has its own obligation isn't a solution, as for the `Box`
/// above: `Pretty (Map Nat Nat ?ord)` waits for `?ord`, then applies.
#[test]
fn a_type_auto_parameter_equated_with_an_unknown_waits() {
    let source = "\
import Std (Nat)

interface Ordered (a: Type) =
  { less: a -> a -> Bool }

interface Pretty (a: Type) =
  { pretty: a -> Text }

instance Ordered.instNat: Ordered Nat :=
  { less = m n => Nat.leq (m + 1) n }

type Map (k: Type) (v: Type) [auto ord: Ordered k] =
  { entries: List (k, v) }

instance Map.instPretty: Pretty (Map k v [ord := o]) :=
  { pretty = m => \"map\" }

def single [auto ord: Ordered k] (x: k): Map k Nat := { entries = [(x, 0)] }

def shown: Text := Pretty.pretty (single (3: Nat))
";
    assert_eq!(load(None, source), (vec![], 1));
}

/// Which parameters of a type are `auto` is part of its hash (only when one
/// is, so other types hash as before).
#[test]
fn a_types_auto_parameters_are_hashed() {
    let hash = |param: &str| {
        let source = format!(
            "interface Ordered (a: Type) =\n  {{ less: a -> a -> Bool }}\n\n\
             type Map (k: Type) {param} =\n  {{ entries: List k }}\n"
        );
        let mut session = Session::new();
        session.load("test.sw", &source).expect("loads");
        let g = &session.elab.ev();
        let id = g
            .env
            .datas()
            .iter()
            .position(|d| &**d.name() == "Map")
            .expect("declared");
        stitchwort_core::hash::data_hash(g, stitchwort_core::DataId(id))
            .expect("in budget")
            .expect("final")
    };
    assert_ne!(hash("[auto ord: Ordered k]"), hash("(ord: Ordered k)"));
}

/// Loads `source`: the definitions that `name`'s elaborated body mentions,
/// in order, and the records it builds.
fn body_of(source: &str, name: &str) -> (Vec<String>, Vec<String>) {
    let mut session = Session::new();
    if let Err(errors) = session.load("test.sw", source) {
        panic!("{errors:#?}");
    }
    let id = session.elab.lookup_def(name).expect("defined");
    let g = &session.elab.ev();
    let body = g.def(id).body().expect("a body");
    let mut defs = Vec::new();
    let mut records = Vec::new();
    for (t, _) in body.subterms() {
        match t {
            stitchwort_core::Term::Def(d) => defs.push(g.def(*d).name().to_string()),
            stitchwort_core::Term::Ctor(d, _, _) if g.data(*d).record() => {
                records.push(g.data(*d).name().to_string())
            }
            _ => {}
        }
    }
    (defs, records)
}

const NAMED: &str = "\
import Std (Nat)

interface Ordered (a: Type) =
  { less: a -> a -> Bool }

interface Pretty (a: Type) =
  { pretty: a -> Text }

instance Ordered.instNat: Ordered Nat :=
  { less = m n => Nat.leq (m + 1) n }

def descending: Ordered Nat :=
  { less = m n => Nat.leq (n + 1) m }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => \"n\" }

instance Pretty.instList [auto p: Pretty a]: Pretty (List a) :=
  { pretty = xs => \"list\" }

type Map (k: Type) (v: Type) [auto ord: Ordered k] =
  { entries: List (k, v) }

instance Map.instPretty: Pretty (Map k v [ord := o]) :=
  { pretty = m => \"map\" }

def single [auto ord: Ordered k] (x: k): Map k Nat := { entries = [(x, 0)] }
";

/// A found instance is in the elaborated term by name, not as its record
/// literal (stage 1, item 13, resolved): with its prerequisites, and with a
/// head's dictionary kept, by name too.
#[test]
fn found_instances_are_named_in_terms() {
    let source = format!(
        "{NAMED}
def nested (xs: List (List Nat)): Text := Pretty.pretty xs
def shown: Text := Pretty.pretty (single 3)
def down: Text := Pretty.pretty (single [ord := descending] 3)
def same (m: Nat) (n: Nat): Bool := m == n
"
    );
    let (defs, records) = body_of(&source, "nested");
    assert_eq!(
        defs,
        [
            "Pretty.pretty",
            "Pretty.instList",
            "Pretty.instList",
            "Pretty.instNat"
        ]
    );
    assert!(records.is_empty(), "{records:?}");
    let (defs, records) = body_of(&source, "shown");
    assert_eq!(
        defs,
        [
            "Pretty.pretty",
            "Ordered.instNat",
            "Map.instPretty",
            "Ordered.instNat",
            "single",
            "Ordered.instNat"
        ]
    );
    assert!(records.is_empty(), "{records:?}");
    let (defs, records) = body_of(&source, "down");
    assert_eq!(
        defs,
        [
            "Pretty.pretty",
            "descending",
            "Map.instPretty",
            "descending",
            "single",
            "descending"
        ]
    );
    assert!(records.is_empty(), "{records:?}");
    // `==` on a library type is still the field's term (stage 2's projection).
    let (defs, _) = body_of(&source, "same");
    assert_eq!(defs, ["Decidable.holds", "Nat.decEq"]);
}

/// An operator whose dictionary is found only after it (a let-bound
/// lambda's, whose parameter type the call after it fixes) is still written
/// as the instance's field, as when the dictionary is found at once: the
/// projection is made at the end, so the term doesn't depend on when the
/// dictionary was found (docs/proposals/postponement.md §5.10). And §9's
/// must-hold for invariant 8: `rule => rule.before == page`, with `rule`'s
/// type fixed by a later argument, is `Nat.decEq`, as with it annotated.
#[test]
fn an_operator_whose_dictionary_is_found_later_is_projected_too() {
    let source = "\
import Std (Nat, Bool, List)

type Rule = { before: Nat, after: Nat }

def late (n: Nat): Bool :=
  let same := x => x == x
  same n

def early (n: Nat): Bool := n == n

def applied [a: Type] (f: a -> Bool) (x: a): Bool := f x

def befores (rule: Rule) (page: Nat): Bool :=
  applied (rule => rule.before == page) rule

def annotated (rule: Rule) (page: Nat): Bool :=
  applied ((rule: Rule) => rule.before == page) rule
";
    for name in ["late", "early", "befores", "annotated"] {
        let (defs, _) = body_of(source, name);
        assert!(defs.iter().any(|d| d == "Nat.decEq"), "{name}: {defs:?}");
        assert!(
            !defs.iter().any(|d| d == "DecEq.decide"),
            "{name}: {defs:?}"
        );
    }
    assert_eq!(body_of(source, "befores"), body_of(source, "annotated"));
}

/// A dot call whose receiver is kept as a term while an operator in it
/// waits for its dictionary (SW-3045): `((x => x * x) 3).toInt` waits for
/// the literal's default to know `.toInt`'s namespace, and keeps the
/// application, whose `x * x` has no dictionary yet. That is no choice made
/// from an unknown (invariant 6): the call is projected at the end, so the
/// term is the one an annotation gives at once.
#[test]
fn a_kept_receiver_with_an_operator_waiting_for_its_dictionary() {
    let source = "\
import Std (Nat, Int)

def kept: Int := ((x => x * x) 3).toInt

def annotated: Int := (((x: Nat) => x * x) 3).toInt
";
    let (defs, _) = body_of(source, "kept");
    assert!(defs.iter().any(|d| d == "Nat.mul"), "{defs:?}");
    assert!(!defs.iter().any(|d| d == "Mul.mul"), "{defs:?}");
    assert_eq!(body_of(source, "kept"), body_of(source, "annotated"));
}

/// A dictionary kept by name is still equal to what it unfolds to, and to
/// another name for the same record: comparison unfolds it when the name
/// alone doesn't settle it.
#[test]
fn a_named_dictionary_equals_its_record() {
    let source = format!(
        "{NAMED}
def alias: Ordered Nat := Ordered.instNat

theorem literal: Ordered.instNat = {{ less = m n => Nat.leq (m + 1) n }} := byComputing
theorem aliased: alias = Ordered.instNat := byComputing
theorem projected: Ordered.less [ordered := alias] 1 2 = True := byComputing
"
    );
    assert_eq!(load(None, &source), (vec![], 0));
    let wrong = format!("{NAMED}\ntheorem wrong: descending = Ordered.instNat := byComputing\n");
    assert_eq!(load(None, &wrong).0, vec!["E-REFL"]);
}

/// A decision procedure whose type is written through a nickname,
/// `DecFineFive := Decidable (Fine 5)`, is found for an `auto` argument: a
/// kept type is glued (D3680), so its head is a call until forced, and
/// `auto` forces it before reading it (SW-3930).
#[test]
fn a_decision_procedure_typed_through_a_nickname_is_found() {
    let source = "\
type Fine (n: Nat): Prop =
  | MkFine

def DecFineFive: Type := Decidable (Fine 5)

instance decFineFive: DecFineFive := { holds = True, sound = h => MkFine, complete = h => byComputing }

def needsFine [auto h: Fine 5]: Nat := 1

def one: Nat := needsFine
";
    assert_eq!(load(None, source), (vec![], 0));
}

const LOCAL_PRETTY: &str = "\
interface Pretty (a: Type) =
  { pretty: a -> Text }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => \"global\" }

def localPretty: Pretty Nat := { pretty = n => \"local\" }

def pinned (p: Pretty Nat): Nat := 0

def viaUnknown: Text :=
  (d =>
    let before := Pretty.pretty (3: Nat)
    let z := pinned d
    Pretty.pretty (z: Nat)) localPretty

def PrettyOr: Bool -> Type
  | True => Pretty Nat
  | False => Nat

def narrowed (b: Bool) (d: PrettyOr b): Text :=
  let before := Pretty.pretty (3: Nat)
  match b with
    | True => Pretty.pretty (4: Nat)
    | False => before

def siblings: (Text, Text) :=
  (((n: Nat) => Pretty.pretty n) 1, ((d: Pretty Nat) => Pretty.pretty (2: Nat)) localPretty)
";

/// The variables that may hold a dictionary are kept per context as they
/// are bound (SW-7297), and each case here is one that keeping them could
/// get wrong: `d` whose type is an unknown when a dictionary is first
/// looked for and `Pretty Nat` once `pinned d` solves it; `d` whose type
/// is stuck on `b` until the `match` refines it to `Pretty Nat`; and a slot
/// that holds a `Nat` in one function and a dictionary in its sibling.
/// Each must find the local dictionary, not the global instance.
#[test]
fn a_local_dictionary_is_found_after_its_type_changes() {
    let right = format!(
        "{LOCAL_PRETTY}
theorem viaUnknownLocal: viaUnknown = \"local\" := byComputing
theorem narrowedLocal: narrowed True localPretty = \"local\" := byComputing
theorem narrowedGlobal: narrowed False 0 = \"global\" := byComputing
theorem siblingsBoth: siblings = (\"global\", \"local\") := byComputing
"
    );
    assert_eq!(load(None, &right).0, Vec::<&str>::new());
    for wrong in [
        "viaUnknown = \"global\"",
        "narrowed True localPretty = \"global\"",
        "siblings = (\"global\", \"global\")",
    ] {
        let source = format!("{LOCAL_PRETTY}\ntheorem wrong: {wrong} := byComputing\n");
        assert_eq!(load(None, &source).0, vec!["E-REFL"], "{wrong}");
    }
}
