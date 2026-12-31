//! The cost audit (docs/proposals/cost-bounds.md §7, check 1; stage 1 of §9):
//! a time function must say exactly how many calls its function makes.
//!
//! For each pair in [`PAIRS`], the function is run on the plain reference
//! evaluator with its calls counted (`reference::count_calls`, the unit of
//! §6.1), and the count must equal the time function's value on the same
//! arguments. It is sampled, not a proof: what it catches is a time function
//! that is wrong where a proof about it would still go through, such as one
//! wrong `+ 1` (the negative test below).
//!
//! Stage 2 derives `f.time` for pure definitions (`crates/elab/src/time.rs`):
//! the pairs whose time function is a derived `f.time` audit the derivation
//! itself, which is made on demand here ([`ensure_time`]). [`SHAPES`] adds
//! the recursion the pilot doesn't have: `decreasing`, mutual, a `let`, an
//! `if`. Building the pair list from the environment, with arguments from
//! the parameters' types, is left for when the audit runs over std.
//! [`audit`] takes any session and pair list.

// The plain evaluator builds a number as `Succ`s and adds by recursing down
// them, so an evaluation nests about four deep per unit of a number it
// adds up: a time of 8800 (`bagOf.time` of 20 numbers), computed there, was
// about 35 thousand nested calls (over 60 MiB in a debug build). The sizes
// are fixed (`SIZES`), so the depth is bounded; the bigger stack gives that
// four times its need.
use crate::common::BIG_STACK as STACK;
use stitchwort_core::machine::TransparencyGuard;
use stitchwort_core::reference;
use stitchwort_core::value::Value;
use stitchwort_core::{DefId, Icit, Term};
use stitchwort_driver::driver::Session;
use stitchwort_driver::project::{DiskFiles, Target};

/// A function and the time function that claims its call counts.
struct Pair {
    /// The function, or a call of it with `{}` where the arguments go.
    f: &'static str,
    /// The time function, or a call of it with `{}` where the arguments
    /// go: a higher-order one takes its cost arguments after them.
    time: &'static str,
    /// The arguments to try both on, as source, for a list of `n` elements.
    args: fn(usize) -> Vec<String>,
    /// Whether the time function counts in calls, so the audit can check it.
    /// The text folds charge `++` what the runtime does (D3873), which no
    /// call count measures: they wait for stage 4's table of natives.
    audited: bool,
}

/// The sizes every pair is tried at.
const SIZES: [usize; 5] = [0, 1, 2, 5, 20];

/// The cost pilot's functions (`examples/projects/accept/cost-pilot`): the
/// list ones by their derived time functions, the text folds by the hand
/// ones that charge `++` what the runtime does.
const PAIRS: &[Pair] = &[
    Pair {
        f: "CostPilot.Lists.revNaive",
        time: "CostPilot.Lists.revNaive.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "Std.List.reverse",
        time: "Std.List.reverse.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "Std.List.reverseOnto",
        time: "Std.List.reverseOnto.time",
        args: |n| vec![numbers(n), numbers(3)],
        audited: true,
    },
    Pair {
        f: "Std.List.append",
        time: "Std.List.append.time",
        args: |n| vec![numbers(n), numbers(2)],
        audited: true,
    },
    Pair {
        f: "CostPilot.Texts.concatRight",
        time: "CostPilot.Texts.concatRight.time",
        args: |n| vec![texts(n)],
        audited: true,
    },
    Pair {
        f: "CostPilot.Texts.concatLeftOnto",
        time: "CostPilot.Texts.concatLeftOnto.time",
        args: |n| vec!["\"ab\"".to_string(), texts(n)],
        audited: true,
    },
    Pair {
        f: "CostPilot.Texts.concatRight",
        time: "CostPilot.Texts.concatRightTime",
        args: |n| vec![texts(n)],
        audited: false,
    },
    Pair {
        f: "CostPilot.Texts.concatLeftOnto",
        time: "CostPilot.Texts.concatLeftOntoTime",
        args: |n| vec!["\"ab\"".to_string(), texts(n)],
        audited: false,
    },
];

/// `[0, 1, …, n - 1]`.
fn numbers(n: usize) -> String {
    let items: Vec<String> = (0..n).map(|i| i.to_string()).collect();
    format!("([{}]: List Nat)", items.join(", "))
}

/// `n` ten-character texts.
fn texts(n: usize) -> String {
    format!("([{}]: List Text)", vec!["\"abcdefghij\""; n].join(", "))
}

/// What one pair gave at one size.
#[derive(Debug)]
struct Sample {
    call: String,
    counted: u64,
    claimed: u64,
    breakdown: String,
}

/// Makes `f.time` if `time` names one: the derived time functions are made
/// on demand, and a program that doesn't name one hasn't made it.
fn ensure_time(session: &mut Session, time: &str) {
    // Every time function the call names: the one audited, and any passed
    // as a cost.
    for name in time.split(' ') {
        if (name.ends_with(".time") || name.ends_with(".failTime"))
            && let Err(d) = session.elab.make_time_named(name)
        {
            panic!("`{name}` isn't made: {d:?}");
        }
    }
}

/// `call` with `args` in place of its `{}`, or after it.
fn with_args(call: &str, args: &str) -> String {
    if call.contains("{}") {
        call.replace("{}", args)
    } else {
        format!("{call} {args}")
    }
}

/// Runs `pair` at every size in [`SIZES`].
fn samples(session: &mut Session, pair: &Pair) -> Vec<Sample> {
    ensure_time(session, pair.time);
    SIZES
        .iter()
        .map(|&n| {
            let args = (pair.args)(n).join(" ");
            let call = with_args(pair.f, &args);
            let (counted, breakdown) = count(session, &call);
            let claimed = time(session, &with_args(pair.time, &args));
            Sample {
                call,
                counted,
                claimed,
                breakdown,
            }
        })
        .collect()
}

/// The audit: every audited pair's count against its time function, at
/// every size. Empty when they all agree.
fn audit(session: &mut Session, pairs: &[Pair]) -> Vec<Sample> {
    (pairs.iter().filter(|p| p.audited))
        .flat_map(|pair| samples(session, pair))
        .filter(|s| s.counted != s.claimed)
        .collect()
}

fn elaborate(session: &mut Session, source: &str) -> Term {
    let expr = session
        .parse_expression("audit", source)
        .unwrap_or_else(|d| panic!("`{source}` doesn't parse: {d:?}"));
    let (term, _) = session
        .elab
        .infer_expr(&expr)
        .unwrap_or_else(|d| panic!("`{source}` doesn't elaborate: {d:?}"));
    term
}

/// The head and arguments of a call, its locations and annotations peeled.
fn spine(term: &Term) -> (&Term, Vec<(&Term, Icit)>) {
    let mut args = Vec::new();
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, t) | Term::Ann(t, _) => head = t,
            Term::App(f, a, icit) => {
                args.push((&**a, *icit));
                head = f;
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

/// The calls `call` makes, on the plain evaluator: its arguments are
/// computed first, uncounted, so only the call itself is measured. Panics
/// if the call doesn't compute to a value.
fn count(session: &mut Session, call: &str) -> (u64, String) {
    // A call that performs abilities can't be an expression on its own: it
    // is counted as `(u: ()) => call` applied to `()`, which runs it to the
    // computation it gives (`Done` or a `Call`). Its arguments are then
    // built inside the count, so they must make no calls.
    let performs = {
        let expr = session.parse_expression("audit", call).unwrap();
        session
            .elab
            .infer_expr(&expr)
            .is_err_and(|d| d.code == "E-ABILITY")
    };
    let term = if performs {
        elaborate(session, &format!("(u: ()) => {call}"))
    } else {
        elaborate(session, call)
    };
    let unit = performs.then(|| elaborate(session, "()"));
    let g = &session.elab.ev();
    let _sealed = unsealed(g);
    reference::set_plain(true);
    let (head, args) = spine(&term);
    let head = reference::eval(g, &[], head).unwrap();
    let mut args: Vec<(Value, Icit)> = (args.into_iter())
        .map(|(a, icit)| (reference::eval(g, &[], a).unwrap(), icit))
        .collect();
    if let Some(unit) = unit {
        args.push((reference::eval(g, &[], &unit).unwrap(), Icit::Explicit));
    }
    // The runtime natives' trusted times (`@[nativeTime]`) are charged as
    // `f.time` charges them.
    let times = session.elab.native_times();
    // Array changes in place, and the copies callers pay, where the
    // derivation's last-use verdicts put them (D3949).
    let sites: Vec<_> = (session.elab.consume_sites().expect("analysed").into_iter())
        .map(|(key, charge)| {
            let charge = match charge {
                stitchwort_elab::consume::SiteCharge::InPlace => reference::SiteCharge::InPlace,
                stitchwort_elab::consume::SiteCharge::Copies(c) => reference::SiteCharge::Copies(
                    (c.into_iter())
                        .map(|(k, path)| (k, path.iter().map(|s| s.ctor_field()).collect()))
                        .collect(),
                ),
            };
            (key, charge)
        })
        .collect();
    let (value, calls) = reference::count_calls_charging(&times, &sites, || {
        args.into_iter()
            .try_fold(head, |f, (a, icit)| reference::apply_icit(g, f, a, icit))
    });
    reference::set_plain(false);
    let value = value.unwrap_or_else(|e| panic!("`{call}` didn't finish: {e:?}"));
    assert!(
        !matches!(value, Value::Neutral(..)),
        "`{call}` is stuck: {value:?}"
    );
    let mut breakdown = (calls.by_def().into_iter())
        .map(|(id, n)| format!("{} {n}", g.def(id).name()))
        .collect::<Vec<_>>();
    if calls.copied() > 0 {
        breakdown.push(format!("array copies {}", calls.copied()));
    }
    let breakdown = breakdown.join(", ");
    (calls.total(), breakdown)
}

/// Every opaque definition's body in use until the guard is dropped, as
/// when a program runs: an abstract type's definitions (`Bag`'s) are
/// sealed while checking.
fn unsealed(g: &stitchwort_core::Ev) -> TransparencyGuard {
    let opaque: Vec<DefId> = (g.env.defs().iter().enumerate())
        .filter(|(_, d)| d.opaque())
        .map(|(i, _)| DefId(i))
        .collect();
    g.machine.transparent.set(opaque.into())
}

/// A time function's value. It is computed on the ordinary reference
/// evaluator, not the plain one the calls are counted on: a time is only a
/// number, the same on either, and the library's bounds go through
/// `Nat.log2`, which tests its argument against `2 ^ 64 - 1`: a literal the
/// plain evaluator builds `Succ` by `Succ` before anything reads it, which
/// never ends (SW-7897: `Map.insertWith`'s bound was stopped at 8 GB).
fn time(session: &mut Session, call: &str) -> u64 {
    let term = elaborate(session, call);
    let g = &session.elab.ev();
    let _sealed = unsealed(g);
    let mut value = reference::eval(g, &[], &term).unwrap();
    // A number is compact, or `Succ`s over one.
    let mut n = 0;
    loop {
        match value {
            Value::Nat(rest) => {
                let rest =
                    u64::try_from(&*rest).unwrap_or_else(|_| panic!("`{call}` is too large"));
                return n + rest;
            }
            Value::Ctor(_, 0, _) => return n,
            Value::Ctor(_, 1, fields) => {
                n += 1;
                value = fields[0].clone();
            }
            other => panic!("`{call}` isn't a number: {other:?}"),
        }
    }
}

/// The cost pilot, loaded, with `extra` (a namespace that may import it).
fn with_pilot(extra: Option<&'static str>, f: impl FnOnce(&mut Session) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../examples/projects/accept/cost-pilot");
            let mut session = Session::for_stack(STACK);
            session.use_test_std_cache();
            if let Err(errors) =
                session.load_project(&DiskFiles { root }, "cost-pilot", &Target::Everything)
            {
                panic!("the cost pilot doesn't load: {errors:#?}");
            }
            if let Some(source) = extra
                && let Err(errors) = session.load("extra.sw", source)
            {
                panic!("doesn't load: {errors:#?}");
            }
            f(&mut session);
        })
        .unwrap()
        .join()
        .unwrap_or_else(|payload| {
            // A panic in the thread is the session that wouldn't load (or a
            // test's own failure), and join otherwise reports only `Any`.
            let message = payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("(not a string)");
            panic!("the cost pilot's session failed: {message}");
        });
}

#[test]
fn the_pilots_time_functions_count_its_calls_exactly() {
    with_pilot(None, |session| {
        for pair in PAIRS {
            for s in samples(session, pair) {
                eprintln!(
                    "{}{}: counted {}, claimed {} ({})",
                    if pair.audited { "" } else { "(stage 4) " },
                    s.call,
                    s.counted,
                    s.claimed,
                    s.breakdown
                );
            }
        }
        let mismatches = audit(session, PAIRS);
        assert!(mismatches.is_empty(), "{mismatches:#?}");
    });
}

/// Recursion of the shapes the pilot lacks, for [`SHAPES`].
const SHAPES_SOURCE: &str = "namespace CostAuditShapes

import Std (Bag, Bool, List, Nat, Map, Set)

def digitsOnto (n: Nat) (acc: List Nat): List Nat
    decreasing n
:=
  if big: 9 < n then digitsOnto (n / 10) [n % 10, ..acc] [decreasing := Nat.divTenLess n big]
  else [n, ..acc]

def isEven: Nat → Bool
  | 0 => True
  | Succ n => isOdd n

def isOdd: Nat → Bool
  | 0 => False
  | Succ n => isEven n

def doubleLength (xs: List Nat): Nat :=
  let n := xs.length
  n + n

def keepSmall: List Nat → List Nat
  | [] => []
  | [x, ..xs] => if x < 3 then [x, ..keepSmall xs] else keepSmall xs

def add (a: Nat) (b: Nat): Nat := a + b

def five: Nat := add 2 3

def useFive (n: Nat): Nat := add five (add five n)

def double (n: Nat): Nat := n + n

def needsProof (n: Nat) (p: n ≤ n + 1): Nat := n

def withProof (n: Nat): Nat := needsProof (double n) (Nat.leAddRight (double n) 1)

def ifBool (b: Bool): Nat := if b then 1 else 2

def matchBool (b: Bool): Nat := match b with
  | True => 1
  | False => 2

def ifLess (n: Nat): Nat := if n < 3 then 1 else 2

def ifEqual (n: Nat): Nat := if n == 3 then 1 else 2

def ifDecided (n: Nat): Nat := if h: n < 3 then 1 else 2

def isZero (n: Nat): Bool := n == 0

def viaMatch (n: Nat): Nat := match n with
  | 0 => 1
  | _ => 2

def viaIf (n: Nat): Nat := if n == 0 then 1 else 2

def ifCalls (n: Nat): Nat := if double n < 3 then 1 else 2

def sortOf (n: Nat): Type := Nat

def litTypeArg (n: Nat): Nat := ((a: Type) => (x: a) => x) (sortOf (double n)) n

def letTypeArg (n: Nat): Nat :=
  let id := (a: Type) => (x: a) => x
  id (sortOf (double n)) n

def bump (n: Nat): Nat := n + 1

def mapBump (xs: List Nat): List Nat := xs.map (x => x + 1)

def filterSmall (xs: List Nat): List Nat := xs.filter (x => x < 3)

def sumFold (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc + x)

def twice (f: Nat → Nat) (n: Nat): Nat := f (f n)

def twiceBump (n: Nat): Nat := twice (k => k + 1) n

def mapWith (f: Nat → Nat) (xs: List Nat): List Nat := xs.map f

def sumAll (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc + x)

def reverseAll (xs: List Nat): List Nat := xs.reverse

def sumReversed: List Nat → Nat := sumAll ∘ reverseAll

def addTo (n: Nat): Nat → Nat := k => k + n

def bumpTwice (n: Nat): Nat → Nat := bump ∘ bump

def bumpAlias: Nat → Nat := bump

def bumpAliasTwice (n: Nat): Nat := bumpAlias (bumpAlias n)

def sumReversedTwice (xs: List Nat): Nat := sumReversed xs + sumReversed (reverseAll xs)

def aliasOfAlias: List Nat → Nat := sumReversed

def sumEachReversed (xss: List (List Nat)): List Nat := xss.map sumReversed

def foldBumpTwice (xs: List Nat): Nat := xs.foldLeft 0 bumpTwice

type Color = | Red | Green | Blue

def smaller [auto ord: Ord a] (x: a) (y: a): a := match Ord.compare x y with
  | Greater => y
  | _ => x

def smallerDot [auto ord: Ord a] (x: a) (y: a): a := match ord.compare x y with
  | Greater => y
  | _ => x

def minimumFrom [auto ord: Ord a] (first: a) (xs: List a): a := match xs with
  | [] => first
  | [x, ..rest] => minimumFrom (smaller first x) rest

def minNat (xs: List Nat): Nat := minimumFrom 1000 xs

def minColor (xs: List Color): Color := minimumFrom Blue xs

def smallerDotNat (x: Nat) (y: Nat): Nat := smallerDot x y

def smallerTo [auto ord: Ord a] (x: a): a → a := smaller x

def total (xs: List Nat): Nat := xs.sumBy (x => x)

def sortNat (xs: List Nat): List Nat := xs.sortOn (x => x)

def sortColorDown (xs: List Color): List Color := xs.sortOnDescending (c => c)

def countAll (xs: List Nat): Map Nat Nat := xs.foldLeft Map.empty (m x => m.insertWith x 1 Nat.add)

def bagOf (xs: List Nat): Bag Nat := xs.toBag

def distinct (xs: List Nat): List (Nat, Nat) := xs.toBag.entries

type Boxed (a: Type) = { inner: a, tag: Nat }

def minPair (xs: List (Nat, Nat)): (Nat, Nat) := minimumFrom (1000, 1000) xs

def minList (xs: List (List Nat)): List Nat := minimumFrom [1000] xs

def minBoxed (xs: List (Boxed Nat)): Boxed Nat := minimumFrom { inner = 1000, tag = 0 } xs

def minNested (xs: List (List (Nat, Nat))): List (Nat, Nat) := minimumFrom [(1000, 0)] xs

def hasPair (set: Set (Nat, Nat)) (at: (Nat, Nat)): Bool := at ∈ set

def hasList (set: Set (List Nat)) (at: List Nat): Bool := at ∈ set

def hasBoxed (set: Set (Boxed Nat)) (at: Boxed Nat): Bool := at ∈ set

def pairSet (xs: List (Nat, Nat)): Set (Nat, Nat) := xs.toSet

def mapAdder (n: Nat) (xs: List Nat): List Nat := xs.map (Nat.add (bump n))

def keepAdder (n: Nat): Nat := match (Nat.add (bump n), n) with
  | (adder, k) => k
";

/// `n` pairs, with repeated first parts so the second decides.
fn pairs(n: usize) -> String {
    let items: Vec<String> = (0..n).map(|i| format!("({}, {i})", i % 3)).collect();
    format!("([{}]: List (Nat, Nat))", items.join(", "))
}

/// `n` lists sharing prefixes, so a comparison walks several elements.
fn lists(n: usize) -> String {
    let items: Vec<String> = (0..n)
        .map(|i| format!("[{}]", vec!["1"; i % 4].join(", ")))
        .collect();
    format!("([{}]: List (List Nat))", items.join(", "))
}

/// `n` records of a type with a type parameter.
fn boxes(n: usize) -> String {
    let items: Vec<String> = (0..n)
        .map(|i| format!("{{ inner = {}, tag = {i} }}", i % 3))
        .collect();
    format!("([{}]: List (CostAuditShapes.Boxed Nat))", items.join(", "))
}

/// `n` lists of pairs.
fn nested(n: usize) -> String {
    let items: Vec<String> = (0..n)
        .map(|i| format!("[{}]", vec!["(1, 2)"; i % 4].join(", ")))
        .collect();
    format!("([{}]: List (List (Nat, Nat)))", items.join(", "))
}

/// `n` colours, cycling.
fn colors(n: usize) -> String {
    let names = ["Blue", "Red", "Green"];
    let all: Vec<&str> = (0..n).map(|k| names[k % 3]).collect();
    format!("[{}]", all.join(", "))
}

/// A `decreasing` definition, a mutual pair, a `let` and an `if`, by their
/// derived time functions.
const SHAPES: &[Pair] = &[
    Pair {
        f: "CostAuditShapes.digitsOnto",
        time: "CostAuditShapes.digitsOnto.time",
        args: |n| vec![(n * 37).to_string(), numbers(2)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.isEven",
        time: "CostAuditShapes.isEven.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.doubleLength",
        time: "CostAuditShapes.doubleLength.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.keepSmall",
        time: "CostAuditShapes.keepSmall.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.useFive",
        time: "CostAuditShapes.useFive.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.withProof",
        time: "CostAuditShapes.withProof.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.ifBool",
        time: "CostAuditShapes.ifBool.time",
        args: |n| vec![if n % 2 == 0 { "True" } else { "False" }.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.matchBool",
        time: "CostAuditShapes.matchBool.time",
        args: |n| vec![if n % 2 == 0 { "True" } else { "False" }.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.ifLess",
        time: "CostAuditShapes.ifLess.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.ifEqual",
        time: "CostAuditShapes.ifEqual.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.ifDecided",
        time: "CostAuditShapes.ifDecided.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.isZero",
        time: "CostAuditShapes.isZero.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.viaMatch",
        time: "CostAuditShapes.viaMatch.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.viaIf",
        time: "CostAuditShapes.viaIf.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // Higher-order (stage 3): std's effect-polymorphic folds timed in a
    // pure use, with a lambda's cost passed for it, and a cost argument
    // given directly for a function whose time is known.
    Pair {
        f: "CostAuditShapes.mapBump",
        time: "CostAuditShapes.mapBump.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.filterSmall",
        time: "CostAuditShapes.filterSmall.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.sumFold",
        time: "CostAuditShapes.sumFold.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.twiceBump",
        time: "CostAuditShapes.twiceBump.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "Std.List.map {} CostAuditShapes.bump",
        time: "Std.List.map.time {} CostAuditShapes.bump (k => 2)",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.twice CostAuditShapes.bump {}",
        time: "CostAuditShapes.twice.time CostAuditShapes.bump {} (k => 2)",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // A function's own time function as the cost of passing it.
    Pair {
        f: "Std.List.map {} CostAuditShapes.bump",
        time: "Std.List.map.time {} CostAuditShapes.bump CostAuditShapes.bump.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    // Point-free (L6 of aoc-2026-bounds.md): a constant whose body is a
    // function value takes the function's parameters, and `∘` is a call
    // of `Function.compose` over both calls.
    Pair {
        f: "CostAuditShapes.sumReversed",
        time: "CostAuditShapes.sumReversed.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.bumpAlias",
        time: "CostAuditShapes.bumpAlias.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // A parameter, then the function it returns: one call on both.
    Pair {
        f: "CostAuditShapes.addTo",
        time: "CostAuditShapes.addTo.time",
        args: |n| vec![n.to_string(), n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.bumpTwice",
        time: "CostAuditShapes.bumpTwice.time",
        args: |n| vec![n.to_string(), n.to_string()],
        audited: true,
    },
    // Calls of function values (SW-5631): a constant's value is computed
    // once, so the call costs the closure's calls on the arguments, its
    // time function on own and eta arguments; passed as a function, the
    // same per call.
    Pair {
        f: "CostAuditShapes.bumpAliasTwice",
        time: "CostAuditShapes.bumpAliasTwice.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.sumReversedTwice",
        time: "CostAuditShapes.sumReversedTwice.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.aliasOfAlias",
        time: "CostAuditShapes.aliasOfAlias.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.sumEachReversed",
        time: "CostAuditShapes.sumEachReversed.time",
        args: |n| vec![format!("[{}, {}]", numbers(n), numbers(n / 2))],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.foldBumpTwice",
        time: "CostAuditShapes.foldBumpTwice.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    // A function parameter passed on to another higher-order function: its
    // cost parameter goes with it.
    Pair {
        f: "CostAuditShapes.mapWith CostAuditShapes.bump {}",
        time: "CostAuditShapes.mapWith.time CostAuditShapes.bump {} CostAuditShapes.bump.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    // Dictionary methods (SW-5596): a cost argument per method a
    // dictionary parameter's calls use, given directly or, at a known
    // instance (`Nat`'s, a declared type's derived `Ord`), its method's
    // own time; a dictionary passed on, to the definition itself too.
    Pair {
        f: "CostAuditShapes.smaller 3 {}",
        time: "CostAuditShapes.smaller.time 3 {} Std.Nat.compare.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // A function value taking a dictionary: the eta parameter comes
    // before the method's cost parameter.
    Pair {
        f: "CostAuditShapes.smallerTo 3 {}",
        time: "CostAuditShapes.smallerTo.time 3 {} Std.Nat.compare.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.smallerDotNat 3 {}",
        time: "CostAuditShapes.smallerDotNat.time 3 {}",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.minNat",
        time: "CostAuditShapes.minNat.time",
        args: |n| vec![format!("(Std.List.reverse {})", numbers(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.minColor",
        time: "CostAuditShapes.minColor.time",
        args: |n| vec![colors(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.total",
        time: "CostAuditShapes.total.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "Std.List.sumBy {} (x => x * 2)",
        // `x * 2` and `Nat.add` are one native call each (`Nat.add.time`
        // counts the definition, until stage 4's table of natives).
        time: "Std.List.sumBy.time {} (x => x * 2) (x => 1) (a b => 1)",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.sortNat",
        time: "CostAuditShapes.sortNat.time",
        args: |n| vec![format!("(Std.List.reverse {})", numbers(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.sortColorDown",
        time: "CostAuditShapes.sortColorDown.time",
        args: |n| vec![colors(n)],
        audited: true,
    },
    // Instances with parameters (SW-5726): the dictionary is built by a
    // call at each use, a record of partly applied functions, and each
    // method call costs the field's function on all its arguments. A
    // pair's, a list's, a record's with a type parameter, and a list's
    // over a pair's (whose inner dictionary is built once, not per
    // comparison).
    Pair {
        f: "CostAuditShapes.minPair",
        time: "CostAuditShapes.minPair.time",
        args: |n| vec![pairs(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.minList",
        time: "CostAuditShapes.minList.time",
        args: |n| vec![lists(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.minBoxed",
        time: "CostAuditShapes.minBoxed.time",
        args: |n| vec![boxes(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.minNested",
        time: "CostAuditShapes.minNested.time",
        args: |n| vec![nested(n)],
        audited: true,
    },
    // A partly applied function passed as a function: its argument is
    // computed once, where it is passed, however many calls the callee
    // makes (none, for the empty list).
    Pair {
        f: "CostAuditShapes.mapAdder 3",
        time: "CostAuditShapes.mapAdder.time 3",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    // A partly applied function kept in data and never called: its
    // argument's calls, and none of its own.
    Pair {
        f: "CostAuditShapes.keepAdder",
        time: "CostAuditShapes.keepAdder.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
];

#[test]
fn derived_time_counts_calls_for_every_recursion_shape() {
    with_pilot(Some(SHAPES_SOURCE), |session| {
        for pair in SHAPES {
            for s in samples(session, pair) {
                eprintln!(
                    "{}: counted {}, claimed {} ({})",
                    s.call, s.counted, s.claimed, s.breakdown
                );
            }
        }
        let mismatches = audit(session, SHAPES);
        assert!(mismatches.is_empty(), "{mismatches:#?}");
    });
}

/// `n` keys `0, 1, …`, each counted once.
fn counts(n: usize) -> String {
    let items: Vec<String> = (0..n).map(|i| format!("({i}, 1)")).collect();
    format!("(Std.Map.fromList [{}]: Map Nat Nat)", items.join(", "))
}

/// `n` items with repeats: `0, 1, 2, 0, 1, 2, …`.
fn repeats(n: usize) -> String {
    let items: Vec<String> = (0..n).map(|i| (i % 3).to_string()).collect();
    format!("([{}]: List Nat)", items.join(", "))
}

/// Times through a quotient (`Map`, and `Bag` built on it): declared
/// bounds (`@[time]`), so the audit checks that the calls counted are at
/// most the time claimed, on whichever tree the runtime holds.
const BOUNDS: &[Pair] = &[
    Pair {
        f: "Std.Map.insertWith {} 1 1 Std.Nat.add",
        time: "Std.Map.insertWith.time {} 1 1 Std.Nat.add (a b => 1) Std.Nat.compare.time",
        args: |n| vec![counts(n)],
        audited: true,
    },
    Pair {
        f: "Std.Map.toList",
        time: "Std.Map.toList.time",
        args: |n| vec![counts(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.countAll",
        time: "CostAuditShapes.countAll.time",
        args: |n| vec![repeats(n)],
        audited: true,
    },
    Pair {
        f: "Std.Map.get {} 1",
        time: "Std.Map.get.time {} 1 Std.Nat.compare.time",
        args: |n| vec![counts(n)],
        audited: true,
    },
    Pair {
        f: "Std.Map.insert {} 1 1",
        time: "Std.Map.insert.time {} 1 1 Std.Nat.compare.time",
        args: |n| vec![counts(n)],
        audited: true,
    },
    Pair {
        f: "Std.Map.size",
        time: "Std.Map.size.time",
        args: |n| vec![counts(n)],
        audited: true,
    },
    Pair {
        f: "Std.Set.contains {} 1",
        time: "Std.Set.contains.time {} 1 Std.Nat.compare.time",
        args: |n| vec![format!("(Std.Set.fromList {})", numbers(n))],
        audited: true,
    },
    Pair {
        f: "Std.Set.fromList",
        time: "Std.Set.fromList.time {} Std.Nat.compare.time",
        args: |n| vec![repeats(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.bagOf",
        time: "CostAuditShapes.bagOf.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.bagOf",
        time: "CostAuditShapes.bagOf.time",
        args: |n| vec![repeats(n)],
        audited: true,
    },
    Pair {
        f: "Std.Bag.entries",
        time: "Std.Bag.entries.time",
        args: |n| vec![format!("(CostAuditShapes.bagOf {})", repeats(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.distinct",
        time: "CostAuditShapes.distinct.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    // Keys whose instance takes parameters (SW-5726).
    Pair {
        f: "CostAuditShapes.hasPair {} (1, 1)",
        time: "CostAuditShapes.hasPair.time {} (1, 1)",
        args: |n| vec![format!("(Std.Set.fromList {})", pairs(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.hasList {} [1, 1]",
        time: "CostAuditShapes.hasList.time {} [1, 1]",
        args: |n| vec![format!("(Std.Set.fromList {})", lists(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.hasBoxed {} { inner = 1, tag = 1 }",
        time: "CostAuditShapes.hasBoxed.time {} { inner = 1, tag = 1 }",
        args: |n| vec![format!("(Std.Set.fromList {})", boxes(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditShapes.pairSet",
        time: "CostAuditShapes.pairSet.time",
        args: |n| vec![pairs(n)],
        audited: true,
    },
];

#[test]
fn declared_times_bound_the_calls_counted() {
    with_pilot(Some(SHAPES_SOURCE), |session| {
        // Loads `Map`'s and `Bag`'s library files, where their times are
        // declared, before `ensure_time` looks for them.
        elaborate(
            session,
            "Std.Bag.entries (CostAuditShapes.bagOf ([1]: List Nat))",
        );
        elaborate(session, "Std.Set.fromList ([1]: List Nat)");
        let mut over = Vec::new();
        for pair in BOUNDS {
            for s in samples(session, pair) {
                eprintln!(
                    "{}: counted {}, claimed at most {} ({})",
                    s.call, s.counted, s.claimed, s.breakdown
                );
                if s.counted > s.claimed {
                    over.push(s);
                }
            }
        }
        assert!(over.is_empty(), "{over:#?}");
    });
}

/// What the runtimes charge (D3873): a constant is computed once, so a use
/// of one is free; a proof argument is erased; an `if` is a branch on its
/// test, and a comparison on numbers is one native call. So an `if` and a
/// `match` making the same choice cost the same.
#[test]
fn constants_proofs_and_if_cost_what_the_runtime_does() {
    with_pilot(Some(SHAPES_SOURCE), |session| {
        let expected = [
            ("useFive 1", 5),
            ("withProof 1", 4),
            ("ifBool True", 1),
            ("matchBool True", 1),
            ("ifLess 1", 2),
            ("ifLess 7", 2),
            ("ifDecided 1", 2),
            ("ifEqual 3", 2),
            ("isZero 0", 2),
            ("viaMatch 0", 1),
            ("viaIf 0", 2),
            // The proposition `double n < 3` is the `if`'s type argument:
            // only the test computes `double n`.
            ("ifCalls 1", 4),
            ("ifCalls 7", 4),
        ];
        for (call, n) in expected {
            let call = format!("CostAuditShapes.{call}");
            let (counted, breakdown) = count(session, &call);
            assert_eq!(counted, n, "{call}: {breakdown}");
        }
        // A type argument of a literal lambda is erased like a
        // definition's, as `f.time` claims it: `sortOf (double n)` computes
        // nothing. (`letTypeArg` has no time function: it calls a local
        // function.)
        for call in ["litTypeArg 1", "letTypeArg 1"] {
            let call = format!("CostAuditShapes.{call}");
            let (counted, breakdown) = count(session, &call);
            assert_eq!(counted, 1, "{call}: {breakdown}");
        }
        ensure_time(session, "CostAuditShapes.litTypeArg.time");
        assert_eq!(time(session, "CostAuditShapes.litTypeArg.time 1"), 1);
    });
}

/// Texts taken apart and built, and `Text`'s operations: a list made of a
/// text and a text made of a list are charged their length plus 1 by both
/// the derivation and the counter, and what the native of an operation
/// does is covered by its definition's.
const TEXT_SOURCE: &str = "namespace CostAuditTexts

import Std (Bool, Char, List, Nat, Option, Text)

def heads (t: Text): (k: Nat) → Nat
  | Zero => 0
  | Succ j =>
    let c := match t with
      | MkText [c, ..rest] => c.toNat
      | MkText [] => 0
    c + heads t j

def unused (t: Text): (k: Nat) → Nat
  | Zero => 0
  | Succ j =>
    let c := match t with
      | MkText _ => 1
    c + unused t j

def builds (cs: List Char): (k: Nat) → Nat
  | Zero => 0
  | Succ j => (if (MkText cs).isEmpty then 0 else 1) + builds cs j

def written: (k: Nat) → Nat
  | Zero => 0
  | Succ j => (if \"abcdefghij\".isEmpty then 0 else 1) + written j

def roundTrip (cs: List Char): List Char := (Text.fromList cs).toList

def firstOf (t: Text): Nat := match t.uncons with
  | Some (c, rest) => c.toNat
  | None => 0

def appended (t: Text): Text := \"x\" ++ t

def number (t: Text): Option Nat := t.toNat

def trimmed (t: Text): Text := t.trim
";

/// A text of `n` letters, and its list.
fn letters(n: usize) -> String {
    format!("\"{}\"", "a".repeat(n))
}

const TEXTS: &[Pair] = &[
    Pair {
        f: "CostAuditTexts.heads",
        time: "CostAuditTexts.heads.time",
        args: |n| vec![letters(n), "3".to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.unused",
        time: "CostAuditTexts.unused.time",
        args: |n| vec![letters(n), "3".to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.builds",
        time: "CostAuditTexts.builds.time",
        args: |n| vec![format!("{}.toList", letters(n)), "3".to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.written",
        time: "CostAuditTexts.written.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.roundTrip",
        time: "CostAuditTexts.roundTrip.time",
        args: |n| vec![format!("{}.toList", letters(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.firstOf",
        time: "CostAuditTexts.firstOf.time",
        args: |n| vec![letters(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.appended",
        time: "CostAuditTexts.appended.time",
        args: |n| vec![letters(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.number",
        time: "CostAuditTexts.number.time",
        args: |n| vec![letters(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditTexts.trimmed",
        time: "CostAuditTexts.trimmed.time",
        args: |n| vec![letters(n)],
        audited: true,
    },
];

#[test]
fn text_operations_cost_the_lists_they_make() {
    with_pilot(Some(TEXT_SOURCE), |session| {
        for pair in TEXTS {
            for s in samples(session, pair) {
                eprintln!(
                    "{}: counted {}, claimed {} ({})",
                    s.call, s.counted, s.claimed, s.breakdown
                );
            }
        }
        let mismatches = audit(session, TEXTS);
        assert!(mismatches.is_empty(), "{mismatches:#?}");
        // By growth: what a loop costs when the text is ten times longer.
        let mut at = |call: &str| time(session, call);
        for (f, dear) in [("heads", true), ("unused", false)] {
            let [short, long] =
                [10, 100].map(|n| at(&format!("CostAuditTexts.{f}.time {} 5", letters(n))));
            assert_eq!(long - short, if dear { 5 * 90 } else { 0 }, "{f}");
        }
        let [short, long] = [10, 100].map(|n| {
            at(&format!(
                "CostAuditTexts.builds.time {}.toList 5",
                letters(n)
            ))
        });
        assert_eq!(long - short, 5 * 90, "builds");
    });
}

/// Every way a program takes a text apart or builds one costs at least the
/// characters, ninety more for a text ninety longer.
#[test]
fn every_way_to_a_text_s_characters_costs_them() {
    let source = r#"namespace TextWays

import Std (Array, List, Nat, Option, Text, Char, Bool, Pair)

def field (t: Text): Nat := match t.chars with
  | [_, .._] => 1
  | [] => 0

def litPattern (t: Text): Nat := match t with
  | "abc" => 1
  | _ => 0

def viaMap (t: Text): Nat := ([t].map (.toList)).length
def viaMapField (t: Text): Nat := ([t].map (.chars)).length
def viaCtor (t: Text): Nat := ([t.chars].map MkText).length
def viaCtorName (cs: List Char): Nat := ([cs].map (x => MkText x)).length
def pairMatch (t: Text): Nat := match (t, 1) with
  | (MkText [c, .._], _) => 1
  | _ => 0
def someMatch (t: Text): Nat := match Some t with
  | Some (MkText [c, .._]) => 1
  | _ => 0
def letMatch (t: Text): Nat :=
  let MkText cs := t
  cs.isEmpty |> (b => if b then 0 else 1)
def lambda (t: Text): Nat := ([t].map (match | MkText [c, .._] => 1 | _ => 0)).length
def nested (p: Pair Text Nat): Nat := match p with
  | MkPair (MkText [c, .._]) n => n
  | _ => 0
def inOption (t: Text): Nat := match t.uncons with
  | Some (c, MkText [d, .._]) => 1
  | _ => 0
def consLit (cs: List Char): Nat := if (MkText ['a', ..cs]).isEmpty then 0 else 1
def interp (t: Text): Nat := if "<${t}>".isEmpty then 0 else 1
def localGo (t: Text) (k: Nat): Nat :=
  def go (j: Nat): Nat := match t with
    | MkText [c, .._] => j
    | _ => 0
  go k
def isPrefix (t: Text): Nat := if t.startsWith "ab" then 1 else 0

"#;
    with_pilot(Some(source), |session| {
        for (f, form) in [
            ("field", "{}"),
            ("litPattern", "{}"),
            ("viaMap", "{}"),
            ("viaMapField", "{}"),
            ("viaCtor", "{}"),
            ("viaCtorName", "{}.toList"),
            ("pairMatch", "{}"),
            ("someMatch", "{}"),
            ("letMatch", "{}"),
            ("lambda", "{}"),
            ("nested", "(MkPair {} 1)"),
            ("inOption", "{}"),
            ("consLit", "{}.toList"),
            ("interp", "{}"),
            ("localGo", "{} 3"),
            ("isPrefix", "{}"),
        ] {
            ensure_time(session, &format!("TextWays.{f}.time"));
            let [short, long] = [10, 100].map(|n| {
                let args = form.replace("{}", &letters(n));
                time(session, &format!("TextWays.{f}.time {args}"))
            });
            assert!(long >= short + 90, "{f}: {short} and {long}");
        }
    });
}

/// SW-8642: a bound that a text's length isn't in is refused where each
/// step of a loop makes a list of the text, or a text of the list.
#[test]
fn a_text_bound_without_its_list_is_refused() {
    for (body, args) in [
        (
            "def f (t: Text): (k: Nat) → Nat\n  | Zero => 0\n  | Succ j => (match t with\n    \
             | MkText [c, ..rest] => 1\n    | MkText [] => 0) + f t j\n",
            "(MkText (List.replicate 2000 'a'))",
        ),
        (
            "def f (t: Text): (k: Nat) → Nat\n  | Zero => 0\n  | Succ j => (match t.toList with\n    \
             | [c, ..rest] => 1\n    | [] => 0) + f t j\n",
            "(MkText (List.replicate 2000 'a'))",
        ),
        (
            "def f (cs: List Char): (k: Nat) → Nat\n  | Zero => 0\n  | Succ j => (if (MkText cs).isEmpty \
             then 0 else 1) + f cs j\n",
            "(List.replicate 2000 'a')",
        ),
        (
            "def f (t: Text): (k: Nat) → Nat\n  | Zero => 0\n  | Succ j => (if (\"x\" ++ t).isEmpty \
             then 0 else 1) + f t j\n",
            "(MkText (List.replicate 2000 'a'))",
        ),
    ] {
        let codes = |bound: usize| {
            let source = format!(
                "import Std (Bool, Char, List, Nat, Text)\n\n{body}\n\
                 theorem cheap: f.time {args} 5 ≤ {bound} := byComputing\n"
            );
            stitchwort_driver::driver::with_stack(STACK, move || {
                let mut session = Session::for_stack(STACK);
                session.use_test_std_cache();
                (session.load("text.sw", &source).err().into_iter().flatten())
                    .filter(|d| d.severity == stitchwort_syntax::Severity::Error)
                    .map(|d| d.code.to_string())
                    .collect::<Vec<_>>()
            })
        };
        assert!(!codes(1000).is_empty(), "accepted: {body}");
        assert_eq!(codes(40_000), Vec::<String>::new(), "{body}");
    }
}

/// `Array`'s operations, charged their trusted times (`@[nativeTime]`,
/// docs/proposals/array-costs.md stage 1) by both the derivation and the
/// counter, and building an array from a list or reading its list back
/// charged a copy, so callers' derived times count exactly.
const ARRAY_SOURCE: &str = "namespace CostAuditArrays

import Std (Array, List, Nat)

def readEach: Array Nat → List Nat → Nat
  | array, [] => 0
  | array, [i, ..rest] => array.getOr i 0 + readEach array rest

def setEach: Array Nat → List Nat → Array Nat
  | array, [] => array
  | array, [i, ..rest] => setEach (array.set i 1) rest

def pushAll: Array Nat → List Nat → Array Nat
  | array, [] => array
  | array, [x, ..rest] => pushAll (array.push x) rest

def popOnce (array: Array Nat): Nat := match array.pop with
  | None => 0
  | Some (rest, x) => x + rest.size

def roundTrip (xs: List Nat): List Nat := xs.toArray.toList

def sizes (xs: List Nat): Nat := (Array.replicate xs.length 0).size + xs.toArray.size

def mapped (xs: List Nat): Array Nat := xs.toArray.map (x => x + 1)

def doubles (n: Nat): Array Nat := Array.tabulate n (i => i * 2)

def lookups (xs: List Nat): Nat := (xs.toArray.get 0).getOr 0 + xs.toArray.getOr 1 0

def ifGreater (a: Array Nat): Nat := if a.size > 1000 then 0 else 1

def ifGreaterBool (a: Array Nat): Nat := if Nat.leq a.size 1000 then 1 else 0

def fromEmpty (xs: List Nat): Array Nat := pushAll Array.empty xs

def isolated (xs: List Nat): Nat := match xs with
  | [] => (Array.empty: Array Nat).size
  | [x, ..rest] => (fromEmpty rest).size + x
";

/// `n` numbers in an array.
fn array(n: usize) -> String {
    format!("({}.toArray)", numbers(n))
}

const ARRAYS: &[Pair] = &[
    Pair {
        f: "CostAuditArrays.readEach",
        time: "CostAuditArrays.readEach.time",
        args: |n| vec![array(n), numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.setEach",
        time: "CostAuditArrays.setEach.time",
        args: |n| vec![array(n), numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.pushAll",
        time: "CostAuditArrays.pushAll.time",
        args: |n| vec![array(n), numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.popOnce",
        time: "CostAuditArrays.popOnce.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.roundTrip",
        time: "CostAuditArrays.roundTrip.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.sizes",
        time: "CostAuditArrays.sizes.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.mapped",
        time: "CostAuditArrays.mapped.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.doubles",
        time: "CostAuditArrays.doubles.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.lookups",
        time: "CostAuditArrays.lookups.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.ifGreater",
        time: "CostAuditArrays.ifGreater.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.ifGreaterBool",
        time: "CostAuditArrays.ifGreaterBool.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.fromEmpty",
        time: "CostAuditArrays.fromEmpty.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditArrays.isolated",
        time: "CostAuditArrays.isolated.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
];

#[test]
fn array_operations_cost_their_natives_times() {
    with_pilot(Some(ARRAY_SOURCE), |session| {
        for pair in ARRAYS {
            for s in samples(session, pair) {
                eprintln!(
                    "{}: counted {}, claimed {} ({})",
                    s.call, s.counted, s.claimed, s.breakdown
                );
            }
        }
        let mismatches = audit(session, ARRAYS);
        assert!(mismatches.is_empty(), "{mismatches:#?}");
        // Reads cost 1 wherever the index is; a change, a copy.
        ensure_time(session, "Std.Array.getOr.time Std.Array.set.time");
        let big = array(100);
        assert_eq!(
            time(session, &format!("Std.Array.getOr.time {big} 50 0")),
            1
        );
        assert_eq!(
            time(session, &format!("Std.Array.set.time {big} 50 7")),
            101
        );
    });
}

/// Last-use charging (D3949, docs/proposals/array-costs.md stage 3): a
/// change at the array's last use costs 1, anywhere else a copy, and a
/// caller passing a shared array to a parameter its callee changes pays the
/// copy there (`stitchwort_elab::consume`). The shapes: a parameter read
/// then changed, a fresh array, a `foldLeft` callback, Day 4's scan
/// (`mergeFrom`), a record taken apart around its array; and the copies: an
/// old version read after, a shared pass, a capture, a constant, a named
/// function passed to one that keeps the array.
const LAST_USE_SOURCE: &str = "namespace CostAuditLastUse

import Std (Array, Bool, List, Nat, Option)

def bumpAt (array: Array Nat) (i: Nat): Array Nat := array.set i (array.getOr i 0 + 1)

def bumpFresh (count: Nat): Nat := (bumpAt (Array.replicate count 0) 3).size

def freshSet (count: Nat): Array Nat := (Array.replicate count 0).set 0 1

def tally (counts: Array Nat) (xs: List Nat): Array Nat :=
  xs.foldLeft counts (acc x => acc.set x (acc.getOr x 0 + 1))

def tallyFresh (xs: List Nat): Nat := (tally (Array.replicate xs.length 0) xs).size

def mergeFrom (cells: Array Nat) (index: Nat): List Nat → Nat
  | [] => cells.size
  | [x, ..rest] => match cells.getOr index 0 + x + 1 with
    | 0 => 0
    | merged => mergeFrom (cells.set index merged) (index + 1) rest

def scan (xs: List Nat): Nat := mergeFrom (Array.replicate xs.length 0) 0 xs

type Table = { cells: Array Nat, total: Nat }

def Table.mark (table: Table) (i: Nat): Table := match table with
  | { cells, total } => { cells = cells.set i 1, total = total + 1 }

def markAll (xs: List Nat): Nat :=
  (xs.foldLeft { cells = Array.replicate xs.length 0, total = 0 } Table.mark).total

def setThenRead (array: Array Nat) (i: Nat): Nat := (array.set i 7).getOr i 0 + array.getOr i 0

def bumpFirst (array: Array Nat): Array Nat := array.set 0 1

def keepAndChange (change: Array Nat → Array Nat) (array: Array Nat): Nat :=
  (change array).size + array.size

def bumpKept (array: Array Nat): Nat := keepAndChange bumpFirst array

def bumpShared (array: Array Nat): Nat := (bumpAt array 0).size + array.size

def captured (array: Array Nat) (xs: List Nat): Nat :=
  (array.set 0 1).size + xs.foldLeft 0 (total x => total + array.getOr x 0)

def pushTwo (count: Nat): Nat :=
  let array := Array.replicate count 0
  let (first, second) := (array.push 1, array.push 2)
  first.size + second.size

def example: Array Nat := Array.replicate 3 0

def setConstant (i: Nat): Nat := (example.set i 1).size

def pushInto (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a => Some (a.push i)
  | None => None

def sizeOf (state: Option (Array Nat)): Nat := match state with
  | Some a => a.size
  | None => 0

def keepAndPush (state: Option (Array Nat)): Nat := sizeOf (pushInto state 0) + sizeOf state

def pushSomeShared (array: Array Nat): Nat := keepAndPush (Some array)

def pushNoneShared (count: Nat): Nat := count + keepAndPush None

def pushSomeFresh (count: Nat): Nat := sizeOf (pushInto (Some (Array.replicate count 0)) 0)

def pushEach (xs: List (Array Nat)) (acc: Array Nat): List (Array Nat) := match xs with
  | [] => []
  | [a, ..rest] => [a.push 0, ..pushEach rest (acc.push 1)]

type Slot = { slot: Option (Array Nat), n: Nat }

def pushSlot (s: Slot): Nat := match s with
  | { slot, n } => match slot with
    | Some a => (a.push n).size
    | None => n

def slotKept (s: Slot): Nat := pushSlot s + sizeOf s.slot

def slotShared (array: Array Nat): Nat := slotKept { slot = Some array, n = 1 }

def slotFresh (count: Nat): Nat := pushSlot { slot = Some (Array.replicate count 0), n = 1 }

type State = { cells: Array Nat, turn: Nat }

def pushState (o: Option State): Nat := match o with
  | Some st => (st.cells.push st.turn).size
  | None => 0

def stateSize (o: Option State): Nat := match o with
  | Some st => st.cells.size
  | None => 0

def stateShared (array: Array Nat): Nat :=
  let o := Some { cells = array, turn = 0 }
  pushState o + stateSize o

def stateFresh (count: Nat): Nat := pushState (Some { cells = Array.replicate count 0, turn = 0 })

type Twin = | Both (x: Array Nat) (y: Array Nat) | Neither

def pushTwin (t: Twin): Nat := match t with
  | Both x y => (x.push 1).size + (y.push 2).size
  | Neither => 0

def twinSize (t: Twin): Nat := match t with
  | Both x y => x.size + y.size
  | Neither => 0

def twinShared (array: Array Nat): Nat :=
  let t := Both array (Array.replicate 2 0)
  pushTwin t + twinSize t

def twinFresh (count: Nat): Nat := pushTwin (Both (Array.replicate count 0) (Array.replicate 2 0))

def pushPoly (s: Option (Array e)) (x: e): Option (Array e) := match s with
  | Some a => Some (a.push x)
  | None => None

def polyShared (array: Array Nat): Nat :=
  let s := Some array
  sizeOf (pushPoly s 7) + sizeOf s

def polyFresh (count: Nat): Nat := sizeOf (pushPoly (Some (Array.replicate count 0)) 7)

type Side = | Lefty (a: Array Nat) | Righty (b: Array Nat) (k: Nat)

def pushSide (s: Side): Nat := match s with
  | Lefty a => (a.push 1).size
  | Righty b k => (b.push k).size

def sideSize (s: Side): Nat := match s with
  | Lefty a => a.size
  | Righty b _ => b.size

def sideShared (array: Array Nat) (count: Nat): Nat :=
  let left := Lefty array
  let right := Righty (Array.replicate count 0) 3
  pushSide left + sideSize left + pushSide right + sideSize right

def sideFresh (count: Nat): Nat := pushSide (Righty (Array.replicate count 0) 3)
def pushUnlessBig (array: Array Nat) (i: Nat): Array Nat :=
  if array.size > 1000 then array else array.push i

def pushUnlessBigFresh (count: Nat): Nat := (pushUnlessBig (Array.replicate count 0) 1).size

def pushUnlessBigShared (array: Array Nat): Nat := (pushUnlessBig array 1).size + array.size

def stepSome (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a => Some (if a.size > 1000 then a else a.push i)
  | None => None

def stepSomeFresh (count: Nat): Nat := match stepSome (Some (Array.replicate count 0)) 1 with
  | Some a => a.size
  | None => 0

type Sack = { items: Array Nat, count: Nat }

def Sack.itemsOf (sack: Sack): Array Nat := sack.items

def growSack (sack: Sack): Array Nat := sack.itemsOf.push 1

def growAndCount (sack: Sack): Nat := (growSack sack).size + sack.count

def growAndKeep (sack: Sack): Nat := (growSack sack).size + sack.items.size

def sackShared (array: Array Nat): Nat := growAndKeep { items = array, count = 0 }

def sackFresh (count: Nat): Nat := (growSack { items = Array.replicate count 0, count = 0 }).size

def wrapSack (array: Array Nat): Sack := { items = array, count = 0 }

def growWrapped (array: Array Nat): Nat := ((wrapSack array).items.push 1).size

def keepWrapped (array: Array Nat): Nat := growWrapped array + array.size

def wrappedFresh (count: Nat): Nat := growWrapped (Array.replicate count 0)

def growLet (array: Array Nat): Nat :=
  let sack: Sack := { items = array, count = 0 }
  (sack.items.push 1).size

def keepLet (array: Array Nat): Nat := growLet array + array.size

def letFresh (count: Nat): Nat := growLet (Array.replicate count 0)

type Crate = { sack: Sack, tag: Nat }

def sackOf (crate: Crate): Sack := crate.sack

def growCrate (crate: Crate): Nat := ((sackOf crate).items.push 1).size

def countCrate (crate: Crate): Nat := growCrate crate + crate.tag

def keepCrate (crate: Crate): Nat := growCrate crate + crate.sack.items.size

def crateShared (array: Array Nat): Nat := keepCrate { sack = { items = array, count = 0 }, tag = 0 }

def crateFresh (count: Nat): Nat := growCrate { sack = { items = Array.replicate count 0, count = 0 }, tag = 0 }

def someOf (array: Array Nat): Option (Array Nat) := Some array

def growSome (array: Array Nat): Nat := match someOf array with
  | Some b => (b.push 1).size
  | None => 0

def keepSome (array: Array Nat): Nat := growSome array + array.size

def someFresh (count: Nat): Nat := growSome (Array.replicate count 0)

type Duo = { left: Array Nat, right: Array Nat }

def duo (l: Array Nat) (r: Array Nat): Duo := { left = l, right = r }

def growLeft (l: Array Nat) (r: Array Nat): Nat := ((duo l r).left.push 1).size + r.size

def leftFresh (count: Nat): Nat := growLeft (Array.replicate count 0) (Array.replicate count 0)

def leftShared (array: Array Nat): Nat := growLeft array (Array.replicate 3 0) + array.size

def leftSame (array: Array Nat): Nat := growLeft array array

def growLeftLet (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  (o.left.push 1).size + r.size

def leftLetFresh (count: Nat): Nat := growLeftLet (Array.replicate count 0) (Array.replicate count 0)

def leftLetShared (array: Array Nat): Nat := growLeftLet array (Array.replicate 3 0) + array.size

def leftLetSame (array: Array Nat): Nat := growLeftLet array array

def leftLetLast (array: Array Nat): Nat := growLeftLet array (Array.replicate 3 0)

def growLeftLetUsesL (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  (o.left.push 1).size + l.size

def leftLetUsesL (count: Nat): Nat := growLeftLetUsesL (Array.replicate count 0) (Array.replicate count 0)

def growLeftLetAgain (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  (o.left.push 1).size + o.left.size

def leftLetAgain (count: Nat): Nat := growLeftLetAgain (Array.replicate count 0) (Array.replicate count 0)

def duoSize (d: Duo): Nat := d.left.size + d.right.size

def growLeftLetWhole (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  (o.left.push 1).size + duoSize o

def leftLetWhole (count: Nat): Nat := growLeftLetWhole (Array.replicate count 0) (Array.replicate count 0)

def growLeftLetBefore (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  duoSize o + (o.left.push 1).size + r.size

def leftLetBefore (count: Nat): Nat := growLeftLetBefore (Array.replicate count 0) (Array.replicate count 0)

def growLeftProj (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  let a := o.left
  (a.push 1).size + r.size

def leftProjFresh (count: Nat): Nat := growLeftProj (Array.replicate count 0) (Array.replicate count 0)

def leftProjShared (array: Array Nat): Nat := growLeftProj array (Array.replicate 3 0) + array.size

def leftProjLast (array: Array Nat): Nat := growLeftProj array (Array.replicate 3 0)

def growLeftProjUsesL (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  let a := o.left
  (a.push 1).size + l.size

def leftProjUsesL (count: Nat): Nat := growLeftProjUsesL (Array.replicate count 0) (Array.replicate count 0)

def growLeftProjAgain (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  let a := o.left
  (a.push 1).size + o.left.size

def leftProjAgain (count: Nat): Nat := growLeftProjAgain (Array.replicate count 0) (Array.replicate count 0)

def growLeftPat (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  let { left = a, right = b } := o
  (a.push 1).size + r.size

def leftPatFresh (count: Nat): Nat := growLeftPat (Array.replicate count 0) (Array.replicate count 0)

def leftPatShared (array: Array Nat): Nat := growLeftPat array (Array.replicate 3 0) + array.size

def leftPatLast (array: Array Nat): Nat := growLeftPat array (Array.replicate 3 0)

def growLeftPatUsesL (l: Array Nat) (r: Array Nat): Nat :=
  let o := duo l r
  let { left = a, right = b } := o
  (a.push 1).size + r.size + l.size

def leftPatUsesL (count: Nat): Nat := growLeftPatUsesL (Array.replicate count 0) (Array.replicate count 0)

def growLeftRec (l: Array Nat) (r: Array Nat): Nat :=
  let o := { left = l, right = r }
  (o.left.push 1).size + r.size

def leftRecFresh (count: Nat): Nat := growLeftRec (Array.replicate count 0) (Array.replicate count 0)

def leftRecShared (array: Array Nat): Nat := growLeftRec array (Array.replicate 3 0) + array.size

def leftRecSame (array: Array Nat): Nat := growLeftRec array array

def leftRecLast (array: Array Nat): Nat := growLeftRec array (Array.replicate 3 0)

def growLeftRecUsesL (l: Array Nat) (r: Array Nat): Nat :=
  let o := { left = l, right = r }
  (o.left.push 1).size + l.size

def leftRecUsesL (count: Nat): Nat := growLeftRecUsesL (Array.replicate count 0) (Array.replicate count 0)

def growLeftRecAgain (l: Array Nat) (r: Array Nat): Nat :=
  let o := { left = l, right = r }
  (o.left.push 1).size + o.left.size

def leftRecAgain (count: Nat): Nat := growLeftRecAgain (Array.replicate count 0) (Array.replicate count 0)

def growLeftRecWhole (l: Array Nat) (r: Array Nat): Nat :=
  let o := { left = l, right = r }
  (o.left.push 1).size + duoSize o

def leftRecWhole (count: Nat): Nat := growLeftRecWhole (Array.replicate count 0) (Array.replicate count 0)

def growLeftRecBefore (l: Array Nat) (r: Array Nat): Nat :=
  let o := { left = l, right = r }
  duoSize o + (o.left.push 1).size + r.size

def leftRecBefore (count: Nat): Nat := growLeftRecBefore (Array.replicate count 0) (Array.replicate count 0)

type Two = | MkTwo (l: Array Nat) (r: Array Nat)

def twoSize (t: Two): Nat := match t with
  | MkTwo a b => a.size + b.size

def growTwoLet (l: Array Nat) (r: Array Nat): Nat :=
  let o := MkTwo l r
  match o with
    | MkTwo x _ => (x.push 1).size + r.size

def twoLetFresh (count: Nat): Nat := growTwoLet (Array.replicate count 0) (Array.replicate count 0)

def twoLetShared (array: Array Nat): Nat := growTwoLet array (Array.replicate 3 0) + array.size

def twoLetSame (array: Array Nat): Nat := growTwoLet array array

def twoLetLast (array: Array Nat): Nat := growTwoLet array (Array.replicate 3 0)

def growTwoLetUsesL (l: Array Nat) (r: Array Nat): Nat :=
  let o := MkTwo l r
  match o with
    | MkTwo x _ => (x.push 1).size + l.size

def twoLetUsesL (count: Nat): Nat := growTwoLetUsesL (Array.replicate count 0) (Array.replicate count 0)

def growTwoLetWhole (l: Array Nat) (r: Array Nat): Nat :=
  let o := MkTwo l r
  match o with
    | MkTwo x _ => (x.push 1).size + twoSize o

def twoLetWhole (count: Nat): Nat := growTwoLetWhole (Array.replicate count 0) (Array.replicate count 0)

type VecTwo: Nat -> Type =
  | VecNil: VecTwo 0
  | VecCons (arr: Array Nat) (rest: VecTwo n): VecTwo (Succ n)

def growVecLet (l: Array Nat) (r: Array Nat): Nat :=
  let o := VecCons l (VecCons r VecNil)
  match o with
    | VecCons _ rest =>
      match rest with
        | VecCons y _ => (y.push 1).size + r.size

def vecLet (count: Nat): Nat := growVecLet (Array.replicate count 0) (Array.replicate count 0)

def two (l: Array Nat) (r: Array Nat): Two := MkTwo l r

def growTwo (l: Array Nat) (r: Array Nat): Nat := match two l r with
  | MkTwo x _ => (x.push 1).size + r.size

def twoFresh (count: Nat): Nat := growTwo (Array.replicate count 0) (Array.replicate count 0)

def twoShared (array: Array Nat): Nat := growTwo array (Array.replicate 3 0) + array.size

def twoSame (array: Array Nat): Nat := growTwo array array

type Holder = { slot: Option (Array Nat), n: Nat }

def slotOf (holder: Holder): Option (Array Nat) := holder.slot

def growSlotOf (holder: Holder): Nat := match slotOf holder with
  | Some b => (b.push 1).size
  | None => 0

def countSlotOf (holder: Holder): Nat := growSlotOf holder + holder.n

def slotOfShared (array: Array Nat): Nat := growSlotOf { slot = Some array, n = 0 } + array.size

def slotOfFresh (count: Nat): Nat := growSlotOf { slot = Some (Array.replicate count 0), n = 0 }

def growSomeLet (array: Array Nat): Nat :=
  let o := someOf array
  match o with
    | Some b => (b.push 1).size
    | None => 0

def keepSomeLet (array: Array Nat): Nat := growSomeLet array + array.size

def someLetFresh (count: Nat): Nat := growSomeLet (Array.replicate count 0)

type R1 = { items: Array Nat, n: Nat }

type R2 = { r1: R1, n: Nat }

type R3 = { r2: R2, n: Nat }

type R4 = { r3: R3, n: Nat }

def wrap3 (array: Array Nat): R3 := { r2 = { r1 = { items = array, n = 0 }, n = 0 }, n = 0 }

def wrap4 (array: Array Nat): R4 := { r3 = wrap3 array, n = 0 }

def grow3 (array: Array Nat): Nat := ((wrap3 array).r2.r1.items.push 1).size

def keep3 (array: Array Nat): Nat := grow3 array + array.size

def grow3Fresh (count: Nat): Nat := grow3 (Array.replicate count 0)

def grow4 (array: Array Nat): Nat := ((wrap4 array).r3.r2.r1.items.push 1).size

def grow4Fresh (count: Nat): Nat := grow4 (Array.replicate count 0)

def either (c: Bool) (a: Array Nat) (e: Array Nat): Duo := if c then { left = a, right = e } else { left = e, right = a }

def growEither (c: Bool) (a: Array Nat) (e: Array Nat): Nat := ((either c a e).left.push 1).size

def keepEither (c: Bool) (array: Array Nat): Nat := growEither c array (Array.replicate 3 0) + array.size

def eitherFresh (c: Bool) (count: Nat): Nat := growEither c (Array.replicate count 0) (Array.replicate count 0)

def apply (a: Array Nat) (f: Array Nat → Array Nat): Array Nat := f a

def keepApplied (array: Array Nat): Nat := ((apply array (x => x)).push 1).size + array.size

def appliedFresh (count: Nat): Nat := ((apply (Array.replicate count 0) (x => x)).push 1).size

def keepApplyNew (array: Array Nat): Nat := ((apply array (_ => Array.replicate 3 0)).push 1).size + array.size

def keepLastOf (arrays: List (Array Nat)) (empty: Array Nat): Nat :=
  ((arrays.foldLeft empty (_ x => x)).push 1).size + arrays.length

def lastOfShared (array: Array Nat): Nat := keepLastOf [array] (Array.replicate 3 0)

def keepFirstOf (arrays: List (Array Nat)) (start: Array Nat): Nat :=
  ((arrays.foldLeft start (acc _ => acc)).push 1).size + start.size

def firstOfFresh (count: Nat): Nat :=
  (([Array.replicate 3 0].foldLeft (Array.replicate count 0) (acc _ => acc)).push 1).size

def keepNested (array: Array Nat): Nat := ((apply array (x => apply x (y => y))).push 1).size + array.size

def twice (a: Array Nat) (f: Array Nat → Array Nat): Array Nat := f (f a)

def keepTwice (array: Array Nat): Nat := ((twice array (x => x)).push 1).size + array.size

def twiceFresh (count: Nat): Nat := ((twice (Array.replicate count 0) (x => x)).push 1).size

type Trio = { a: Array Nat, b: Array Nat, c: Array Nat }

def foldTrio (xs: List Nat) (acc: Trio) (f: Trio → Nat → Trio): Trio := match xs with
  | [] => acc
  | [x, ..rest] => foldTrio rest (f acc x) f

def growRotated (array: Array Nat): Nat :=
  ((foldTrio [1, 2] { a = Array.replicate 3 0, b = Array.replicate 3 0, c = array } (t _ => { a = t.b, b = t.c, c = t.a })).a.push 1).size

def keepRotated (array: Array Nat): Nat := growRotated array + array.size

def growRotatedB (array: Array Nat): Nat :=
  ((foldTrio [1] { a = Array.replicate 3 0, b = array, c = Array.replicate 3 0 } (t _ => { a = t.b, b = t.c, c = t.a })).a.push 1).size

def keepRotatedB (array: Array Nat): Nat := growRotatedB array + array.size

def rotatedFresh (count: Nat): Nat := growRotated (Array.replicate count 0)

def handSome (a: Array Nat) (f: Option (Array Nat) → Nat): Nat := f (Some a)

def pushOpt (o: Option (Array Nat)): Nat := match o with
  | Some b => (b.push 1).size
  | None => 0

def growHandedSome (array: Array Nat): Nat := handSome array pushOpt

def keepHandedSome (array: Array Nat): Nat := growHandedSome array + array.size

def handedSomeFresh (count: Nat): Nat := growHandedSome (Array.replicate count 0)

def growHandedSomeLam (array: Array Nat): Nat := handSome array (match
  | Some b => (b.push 1).size
  | None => 0)

def keepHandedSomeLam (array: Array Nat): Nat := growHandedSomeLam array + array.size

def handSack (a: Array Nat) (f: Sack → Nat): Nat := f { items = a, count = 0 }

def pushSackItems (sack: Sack): Nat := (sack.items.push 1).size

def growHandedSack (array: Array Nat): Nat := handSack array pushSackItems

def keepHandedSack (array: Array Nat): Nat := growHandedSack array + array.size

def handedSackFresh (count: Nat): Nat := growHandedSack (Array.replicate count 0)

type Boxed = { inner: Duo, tag: Nat }

def boxed (duo: Duo) (f: Boxed → Array Nat): Array Nat := f { inner = duo, tag = 0 }

def growBoxed (array: Array Nat): Nat :=
  ((boxed { left = Array.replicate 3 0, right = array } (b => b.inner.right)).push 1).size

def keepBoxed (array: Array Nat): Nat := growBoxed array + array.size

def boxedFresh (count: Nat): Nat := growBoxed (Array.replicate count 0)

def growBoxedLeft (array: Array Nat): Nat :=
  ((boxed { left = Array.replicate 3 0, right = array } (b => b.inner.left)).push 1).size

def keepBoxedLeft (array: Array Nat): Nat := growBoxedLeft array + array.size

def boxedCount (duo: Duo) (f: Boxed → Nat): Nat := f { inner = duo, tag = 0 }

def growInLambda (array: Array Nat): Nat :=
  boxedCount { left = Array.replicate 3 0, right = array } (b => (b.inner.right.push 1).size)

def keepInLambda (array: Array Nat): Nat := growInLambda array + array.size

def inLambdaFresh (count: Nat): Nat := growInLambda (Array.replicate count 0)

type DeepR = { e: Array Nat, f: Array Nat }

type DeepC = { z: Nat, d: DeepR }

type DeepB = { c: DeepC }

type DeepA = { b: DeepB }

type DeepX = { a: DeepA }

def deepHand (g: Nat → DeepR) (h: DeepA → Nat): Nat :=
  let x: DeepX := { a = { b = { c = { z = 0, d = g 0 } } } }
  h x.a

def pushDeepE (y: DeepA): Nat := (y.b.c.d.e.push 1).size

def growDeepHanded (array: Array Nat): Nat := deepHand (_ => { e = array, f = Array.replicate 3 0 }) pushDeepE

def keepDeepHanded (array: Array Nat): Nat := growDeepHanded array + array.size

def deepResult (g: Nat → DeepR): DeepA :=
  let x: DeepX := { a = { b = { c = { z = 0, d = g 0 } } } }
  x.a

def growDeepResult (array: Array Nat): Nat :=
  ((deepResult (_ => { e = array, f = Array.replicate 3 0 })).b.c.d.e.push 1).size

def keepDeepResult (array: Array Nat): Nat := growDeepResult array + array.size

def handResult (g: Nat → Array Nat) (f: Duo → Nat): Nat := f { left = g 0, right = Array.replicate 3 0 }

def handResultFresh (count: Nat): Nat := handResult (_ => Array.replicate count 0) (d => (d.left.push 1).size)

def keepHandResult (array: Array Nat): Nat := handResult (_ => array) (d => (d.left.push 1).size) + array.size

def keepHandResultRight (array: Array Nat): Nat := handResult (_ => array) (d => (d.right.push 1).size) + array.size

def innerHand (p: Array Nat) (f: Duo → Nat): Nat := f { left = Array.replicate 2 0, right = p }

def outerHand (q: Array Nat) (g: Duo → Nat): Nat := innerHand q g

def growOuter (array: Array Nat): Nat := outerHand array (d => (d.right.push 1).size)

def keepOuter (array: Array Nat): Nat := growOuter array + array.size

def outerFresh (count: Nat): Nat := growOuter (Array.replicate count 0)

def walkFold (n: Nat) (d: Duo) (f: Duo → Duo): Duo := match n with
  | Zero => d
  | Succ k => walkFold k (f d) f

def growFold (array: Array Nat): Nat :=
  let d := walkFold 3 { left = array, right = Array.replicate 3 0 } (t => { left = t.right, right = t.left.push 1 })
  d.left.size + d.right.size

def keepFold (array: Array Nat): Nat := growFold array + array.size

def walkSwap (n: Nat) (p: Array Nat) (f: Duo → Duo): Duo := match n with
  | Zero => { left = p, right = Array.replicate 3 0 }
  | Succ k => f (walkSwap k p f)

def growSwap (array: Array Nat): Nat :=
  let d := walkSwap 3 array (t => { left = t.right, right = t.left })
  (d.left.push 1).size + (d.right.push 1).size

def keepSwap (array: Array Nat): Nat := growSwap array + array.size

def swapFresh (count: Nat): Nat := growSwap (Array.replicate count 0)

def handCycle (n: Nat) (p: Array Nat) (f: Duo → Nat): Nat := match n with
  | Zero => f { left = Array.replicate 3 0, right = p }
  | Succ k => handCycle k p (d => f { left = d.right, right = d.left })

def growCycle (array: Array Nat): Nat := handCycle 1 array (d => (d.left.push 1).size)

def keepCycle (array: Array Nat): Nat := growCycle array + array.size

def cycleFresh (count: Nat): Nat := growCycle (Array.replicate count 0)

def walkKeep (n: Nat) (l: Array Nat) (r: Array Nat): Nat := match n with
  | Zero => l.size + r.size
  | Succ j =>
    let o := { left = l, right = r }
    walkKeep j (o.left.push 1) o.left

def walkKeepFresh (count: Nat): Nat := walkKeep 3 (Array.replicate count 0) (Array.replicate count 0)

def walkMove (n: Nat) (l: Array Nat) (r: Array Nat): Nat := match n with
  | Zero => l.size + r.size
  | Succ j =>
    let o := { left = l, right = r }
    walkMove j (o.left.push 1) o.right

def walkMoveFresh (count: Nat): Nat := walkMove 3 (Array.replicate count 0) (Array.replicate count 0)

def walkDead (n: Nat) (l: Array Nat) (r: Array Nat): Nat := match n with
  | Zero => l.size
  | Succ j =>
    let o := { left = l, right = r }
    walkDead j (o.left.push 1) o.left

def walkDeadFresh (count: Nat): Nat := walkDead 3 (Array.replicate count 0) (Array.replicate count 0)

def ignores (a: Array Nat) (b: Array Nat): Nat := a.size

def pushIgnoring (l: Array Nat): Nat := ignores (l.push 1) l

def ignoringFresh (count: Nat): Nat := pushIgnoring (Array.replicate count 0)

def sizeOfDuo (o: Duo) (x: Nat): Nat := o.left.size

def growDuoCase (o: Duo): Nat := (o.left.push 1).size + sizeOfDuo o 0

def duoCaseFresh (count: Nat): Nat := growDuoCase { left = Array.replicate count 0, right = Array.replicate count 0 }

def keepsLeft (l: Array Nat) (r: Array Nat): Nat :=
  let o: Duo := { left = l, right = r }
  ([1, 2, 3].map (u => o.left.size + u)).sum

def pushKeepsLeft (a: Array Nat): Nat := keepsLeft (a.push 1) a

def keepsLeftFresh (count: Nat): Nat := pushKeepsLeft (Array.replicate count 0)

def ignoresNat (a: Array Nat) (b: Nat): Nat := b

def pushPartial (l: Array Nat): Nat := (l.push 1).size + ([1, 2].map (ignoresNat l)).sum

def partialFresh (count: Nat): Nat := pushPartial (Array.replicate count 0)

type Held = { cells: Array Nat, n: Nat }

def heldSize (h: Held): Nat := h.cells.size

def holdOther (s: Held) (c: Bool): Held :=
  let { cells, n } := s
  let same: Held := { cells, n }
  if c then same else { cells = cells.set 0 7, n = n + 1 }

def holdOtherFresh (count: Nat): Nat := (holdOther { cells = Array.replicate count 0, n = 0 } False).n

def holdAfter (s: Held) (c: Bool): (Held, Nat) :=
  let { cells, n } := s
  let same: Held := { cells, n }
  if c then (same, 0) else ({ cells = cells.set 0 7, n = n + 1 }, same.cells.size)

def holdAfterFresh (count: Nat): Nat := (holdAfter { cells = Array.replicate count 0, n = 0 } False).snd

def holdPassed (s: Held) (c: Bool): (Held, Nat) :=
  let { cells, n } := s
  let same: Held := { cells, n }
  if c then (same, 0) else ({ cells = cells.set 0 7, n = n + 1 }, heldSize same)

def holdPassedFresh (count: Nat): Nat := (holdPassed { cells = Array.replicate count 0, n = 0 } False).snd

def holdLambda (s: Held) (c: Bool): (Held, Nat) :=
  let { cells, n } := s
  let same: Held := { cells, n }
  let f := (u: Nat) => same.cells.size + u
  if c then (same, 0) else ({ cells = cells.set 0 7, n = n + 1 }, f 1)

def holdLambdaFresh (count: Nat): Nat := (holdLambda { cells = Array.replicate count 0, n = 0 } False).snd

def holdMatch (s: Held) (o: Option Nat) (c: Bool): Held :=
  let { cells, n } := s
  let same: Held := { cells, n }
  if c then same
  else
    match o with
      | Some v => { cells = cells.set 0 v, n = n + 1 }
      | None => same

def holdMatchFresh (count: Nat): Nat := (holdMatch { cells = Array.replicate count 0, n = 0 } (Some 3) False).n

def holdMatchAfter (s: Held) (o: Option Nat) (c: Bool): (Held, Nat) :=
  let { cells, n } := s
  let same: Held := { cells, n }
  if c then (same, 0)
  else
    match o with
      | Some v => ({ cells = cells.set 0 v, n = n + 1 }, same.cells.size)
      | None => (same, 1)

def holdMatchAfterFresh (count: Nat): Nat := (holdMatchAfter { cells = Array.replicate count 0, n = 0 } (Some 3) False).snd

def holdElse (s: Held) (o: Option Nat): Held :=
  let { cells, n } := s
  let same: Held := { cells, n }
  let Some kept := o else same
  match o with
    | Some v => if v == kept then { cells = cells.set 0 v, n = n + 1 } else same
    | None => same

def holdElseFresh (count: Nat): Nat := (holdElse { cells = Array.replicate count 0, n = 0 } (Some 3)).n

def holdElseAfter (s: Held) (o: Option Nat): (Held, Nat) :=
  let { cells, n } := s
  let same: Held := { cells, n }
  let Some kept := o else (same, 0)
  match o with
    | Some v => ({ cells = cells.set 0 v, n = n + 1 }, same.cells.size)
    | None => (same, kept)

def holdElseAfterFresh (count: Nat): Nat := (holdElseAfter { cells = Array.replicate count 0, n = 0 } (Some 3)).snd

def dropsHeld (cells: Array Nat) (same: Held) (o: Option Nat): Held :=
  match o with
    | Some v => { cells = cells.set 0 v, n = 1 }
    | None => same

def holdCallee (s: Held) (o: Option Nat): Held :=
  let { cells, n } := s
  let same: Held := { cells, n }
  dropsHeld cells same o

def holdCalleeFresh (count: Nat): Nat := (holdCallee { cells = Array.replicate count 0, n = 0 } (Some 3)).n

def keepsHeld (cells: Array Nat) (same: Held) (o: Option Nat): (Held, Nat) :=
  match o with
    | Some v => ({ cells = cells.set 0 v, n = 1 }, same.cells.size)
    | None => (same, 0)

def holdCalleeKept (s: Held) (o: Option Nat): (Held, Nat) :=
  let { cells, n } := s
  let same: Held := { cells, n }
  keepsHeld cells same o

def holdCalleeKeptFresh (count: Nat): Nat := (holdCalleeKept { cells = Array.replicate count 0, n = 0 } (Some 3)).snd

def holdLiteral (s: Held) (o: Option Nat): Held :=
  let { cells, n } := s
  dropsHeld cells { cells, n } o

def holdLiteralFresh (count: Nat): Nat := (holdLiteral { cells = Array.replicate count 0, n = 0 } (Some 3)).n

def holdLiteralKept (s: Held) (o: Option Nat): (Held, Nat) :=
  let { cells, n } := s
  keepsHeld cells { cells, n } o

def holdLiteralKeptFresh (count: Nat): Nat := (holdLiteralKept { cells = Array.replicate count 0, n = 0 } (Some 3)).snd

def recDrops (cells: Array Nat) (same: Held) (o: Option Nat) (k: Nat): Held :=
  match o with
    | Some v => { cells = cells.set 0 v, n = 1 }
    | None =>
      match k with
        | 0 => same
        | Succ j => recDrops cells same None j

def recNamedFresh (count: Nat): Nat :=
  let start: Held := { cells = Array.replicate count 0, n = 0 }
  let { cells, n } := start
  let same: Held := { cells, n }
  (recDrops cells same (Some 3) 3).n

def recLiteralFresh (count: Nat): Nat :=
  let start: Held := { cells = Array.replicate count 0, n = 0 }
  let { cells, n } := start
  (recDrops cells { cells, n } (Some 3) 3).n

def recPing (cells: Array Nat) (same: Held) (k: Nat) (o: Option Nat): Held :=
  match o with
    | None => same
    | Some _ =>
      match k with
        | 0 => { cells = cells.set 0 1, n = 0 }
        | Succ j => recPong cells same j o

def recPong (cells: Array Nat) (same: Held) (k: Nat) (o: Option Nat): Held :=
  match o with
    | None => same
    | Some _ =>
      match k with
        | 0 => { cells = cells.set 0 2, n = 0 }
        | Succ j => recPing cells same j o

def recMutualFresh (count: Nat): Nat :=
  let start: Held := { cells = Array.replicate count 0, n = 0 }
  let { cells, n } := start
  let same: Held := { cells, n }
  (recPing cells same 3 (Some 1)).n

def recIgnores (cells: Array Nat) (same: Held) (k: Nat): Held :=
  match k with
    | 0 => { cells = cells.set 0 1, n = 0 }
    | Succ j => recIgnores cells { cells = Array.replicate 1 0, n = j } j

def recIgnoredFresh (count: Nat): Nat :=
  let start: Held := { cells = Array.replicate count 0, n = 0 }
  let { cells, n } := start
  let same: Held := { cells, n }
  (recIgnores cells same 0).n

def recHandsOn (cells: Array Nat) (same: Held) (k: Nat): Held :=
  match k with
    | 0 => { cells = cells.set 0 1, n = 0 }
    | Succ j => recHandsOn cells same j

def recHandedFresh (count: Nat): Nat :=
  let start: Held := { cells = Array.replicate count 0, n = 0 }
  let { cells, n } := start
  let same: Held := { cells, n }
  (recHandsOn cells same 0).n

def recHandedLiteralFresh (count: Nat): Nat :=
  let start: Held := { cells = Array.replicate count 0, n = 0 }
  let { cells, n } := start
  (recHandsOn cells { cells, n } 0).n

def recTwice (a: Array Nat) (b: Array Nat) (o: Option Nat) (k: Nat): Array Nat :=
  match o with
    | Some v => a.set 0 v
    | None =>
      match k with
        | 0 => b
        | Succ j => recTwice a a None j

def recTwiceFresh (count: Nat): Nat :=
  let cells := Array.replicate count 0
  (recTwice cells cells (Some 3) 3).size

def resultStep (s: Held) (o: Option Nat) (k: Nat): (Held, Bool) :=
  match k with
    | Succ j => resultStep s o j
    | 0 =>
      let { cells, n } := s
      let same: Held := { cells, n }
      match o with
        | Some v => ({ cells = cells.set 0 v, n = n + 1 }, True)
        | None => (same, False)

def resultStepFresh (count: Nat): Nat :=
  match resultStep { cells = Array.replicate count 0, n = 0 } None 2 with
    | (next, _) => (next.cells.set 0 1).size

def resultKept (s: Held) (o: Option Nat) (k: Nat): (Held, Held) :=
  match k with
    | Succ j => resultKept s o j
    | 0 =>
      let { cells, n } := s
      let same: Held := { cells, n }
      match o with
        | Some v => ({ cells = cells.set 0 v, n }, { cells = Array.replicate 1 0, n })
        | None => (same, { cells, n })

def resultKeptFresh (count: Nat): Nat :=
  match resultKept { cells = Array.replicate count 0, n = 0 } None 2 with
    | (next, other) => (next.cells.set 0 1).size + other.n

def resultSplit (s: Held) (k: Nat): (Held, List (Array Nat)) :=
  match k with
    | Succ j => resultSplit s j
    | 0 =>
      let { cells, n } := s
      ({ cells, n }, [Array.replicate 1 n].map (x => x))

def resultSplitFresh (count: Nat): Nat :=
  match resultSplit { cells = Array.replicate count 0, n = 0 } 2 with
    | (next, other) => (next.cells.set 0 1).size + other.length

def resultSplitKept (s: Held) (k: Nat): (Held, List (Array Nat)) :=
  match k with
    | Succ j => resultSplitKept s j
    | 0 =>
      let { cells, n } := s
      ({ cells, n }, [cells].map (x => x))

def resultSplitKeptFresh (count: Nat): Nat :=
  match resultSplitKept { cells = Array.replicate count 0, n = 0 } 2 with
    | (next, other) => (next.cells.set 0 1).size + other.length

def resultHands (c: Array Nat) (s: Held) (mk: Array Nat -> Array Nat) (k: Nat): (Held, Array Nat) :=
  match k with
    | Succ j => resultHands c s mk j
    | 0 => (s, mk c)

def resultHandsFresh (count: Nat): Nat :=
  let cells := Array.replicate count 0
  let same: Held := { cells, n = 0 }
  match resultHands cells same (x => x) 2 with
    | (r, q) => (r.cells.set 0 1).size + q.size

def resultHandsTwice (c: Array Nat) (s: Array Nat) (mk: Array Nat -> Array Nat) (k: Nat):
    (Array Nat, Array Nat) :=
  match k with
    | Succ j => resultHandsTwice c s mk j
    | 0 => (s, mk c)

def resultHandsTwiceFresh (count: Nat): Nat :=
  let cells := Array.replicate count 0
  match resultHandsTwice cells cells (x => x) 2 with
    | (r, q) => (r.set 0 1).size + q.size

type HandsCb = { f: Array Nat -> Array Nat, m: Nat }

def resultField (c: Array Nat) (s: Array Nat) (cb: HandsCb) (k: Nat): (Array Nat, Array Nat) :=
  match k with
    | Succ j => resultField c s cb j
    | 0 => (s, cb.f c)

def resultFieldFresh (count: Nat): Nat :=
  let cells := Array.replicate count 0
  match resultField cells cells { f = x => x, m = 0 } 2 with
    | (r, q) => (r.set 0 1).size + q.size

type HandsBoth = { cells: Array Nat, f: Array Nat -> Array Nat }

def resultBoth (c: Array Nat) (s: HandsBoth) (k: Nat): (Array Nat, Array Nat) :=
  match k with
    | Succ j => resultBoth c s j
    | 0 => (s.cells, s.f c)

def resultBothFresh (count: Nat): Nat :=
  let cells := Array.replicate count 0
  match resultBoth cells { cells, f = x => x } 2 with
    | (r, q) => (r.set 0 1).size + q.size
";

const LAST_USE: &[Pair] = &[
    Pair {
        f: "CostAuditLastUse.bumpAt",
        time: "CostAuditLastUse.bumpAt.time",
        args: |n| vec![array(n), "0".into()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.freshSet",
        time: "CostAuditLastUse.freshSet.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.tally",
        time: "CostAuditLastUse.tally.time",
        args: |n| vec![array(n), numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.tallyFresh",
        time: "CostAuditLastUse.tallyFresh.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.scan",
        time: "CostAuditLastUse.scan.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.markAll",
        time: "CostAuditLastUse.markAll.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.setThenRead",
        time: "CostAuditLastUse.setThenRead.time",
        args: |n| vec![array(n), "0".into()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.bumpShared",
        time: "CostAuditLastUse.bumpShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.pushTwo",
        time: "CostAuditLastUse.pushTwo.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.captured",
        time: "CostAuditLastUse.captured.time",
        args: |n| vec![array(n), numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.bumpKept",
        time: "CostAuditLastUse.bumpKept.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.setConstant",
        time: "CostAuditLastUse.setConstant.time",
        args: |_| vec!["0".into()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.pushSomeShared",
        time: "CostAuditLastUse.pushSomeShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.pushNoneShared",
        time: "CostAuditLastUse.pushNoneShared.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.pushSomeFresh",
        time: "CostAuditLastUse.pushSomeFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.slotShared",
        time: "CostAuditLastUse.slotShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.slotFresh",
        time: "CostAuditLastUse.slotFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.stateShared",
        time: "CostAuditLastUse.stateShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.stateFresh",
        time: "CostAuditLastUse.stateFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twinShared",
        time: "CostAuditLastUse.twinShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twinFresh",
        time: "CostAuditLastUse.twinFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.polyShared",
        time: "CostAuditLastUse.polyShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.polyFresh",
        time: "CostAuditLastUse.polyFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.sideShared",
        time: "CostAuditLastUse.sideShared.time",
        args: |n| vec![array(n), n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.sideFresh",
        time: "CostAuditLastUse.sideFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.pushUnlessBig",
        time: "CostAuditLastUse.pushUnlessBig.time",
        args: |n| vec![array(n), "0".into()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.pushUnlessBigShared",
        time: "CostAuditLastUse.pushUnlessBigShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.stepSome",
        time: "CostAuditLastUse.stepSome.time",
        args: |n| vec![format!("(Some {})", array(n)), "0".into()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.growAndCount",
        time: "CostAuditLastUse.growAndCount.time",
        args: |n| vec![format!("{{ items = {}, count = 0 }}", array(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.sackShared",
        time: "CostAuditLastUse.sackShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.sackFresh",
        time: "CostAuditLastUse.sackFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepWrapped",
        time: "CostAuditLastUse.keepWrapped.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.wrappedFresh",
        time: "CostAuditLastUse.wrappedFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepLet",
        time: "CostAuditLastUse.keepLet.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.letFresh",
        time: "CostAuditLastUse.letFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.countCrate",
        time: "CostAuditLastUse.countCrate.time",
        args: |n| {
            vec![format!(
                "{{ sack = {{ items = {}, count = 0 }}, tag = 0 }}",
                array(n)
            )]
        },
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.crateShared",
        time: "CostAuditLastUse.crateShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.crateFresh",
        time: "CostAuditLastUse.crateFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepSome",
        time: "CostAuditLastUse.keepSome.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.someFresh",
        time: "CostAuditLastUse.someFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.growLeft",
        time: "CostAuditLastUse.growLeft.time",
        args: |n| vec![array(n), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftFresh",
        time: "CostAuditLastUse.leftFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftShared",
        time: "CostAuditLastUse.leftShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftSame",
        time: "CostAuditLastUse.leftSame.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    // The same through a `let` (SW-7095).
    Pair {
        f: "CostAuditLastUse.growLeftLet",
        time: "CostAuditLastUse.growLeftLet.time",
        args: |n| vec![array(n), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetFresh",
        time: "CostAuditLastUse.leftLetFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetShared",
        time: "CostAuditLastUse.leftLetShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetSame",
        time: "CostAuditLastUse.leftLetSame.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetLast",
        time: "CostAuditLastUse.leftLetLast.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetUsesL",
        time: "CostAuditLastUse.leftLetUsesL.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetAgain",
        time: "CostAuditLastUse.leftLetAgain.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetWhole",
        time: "CostAuditLastUse.leftLetWhole.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftLetBefore",
        time: "CostAuditLastUse.leftLetBefore.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // A field read or matched out of the `let` variable (SW-7108).
    Pair {
        f: "CostAuditLastUse.growLeftProj",
        time: "CostAuditLastUse.growLeftProj.time",
        args: |n| vec![array(n), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftProjFresh",
        time: "CostAuditLastUse.leftProjFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftProjShared",
        time: "CostAuditLastUse.leftProjShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftProjLast",
        time: "CostAuditLastUse.leftProjLast.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftProjUsesL",
        time: "CostAuditLastUse.leftProjUsesL.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftProjAgain",
        time: "CostAuditLastUse.leftProjAgain.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.growLeftPat",
        time: "CostAuditLastUse.growLeftPat.time",
        args: |n| vec![array(n), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftPatFresh",
        time: "CostAuditLastUse.leftPatFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftPatShared",
        time: "CostAuditLastUse.leftPatShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftPatLast",
        time: "CostAuditLastUse.leftPatLast.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftPatUsesL",
        time: "CostAuditLastUse.leftPatUsesL.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // A `let` bound to a record literal or a constructor application
    // keeps per-field precision too (SW-7107).
    Pair {
        f: "CostAuditLastUse.growLeftRec",
        time: "CostAuditLastUse.growLeftRec.time",
        args: |n| vec![array(n), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecFresh",
        time: "CostAuditLastUse.leftRecFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecShared",
        time: "CostAuditLastUse.leftRecShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecSame",
        time: "CostAuditLastUse.leftRecSame.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecLast",
        time: "CostAuditLastUse.leftRecLast.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecUsesL",
        time: "CostAuditLastUse.leftRecUsesL.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecAgain",
        time: "CostAuditLastUse.leftRecAgain.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecWhole",
        time: "CostAuditLastUse.leftRecWhole.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.leftRecBefore",
        time: "CostAuditLastUse.leftRecBefore.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.growTwoLet",
        time: "CostAuditLastUse.growTwoLet.time",
        args: |n| vec![array(n), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoLetFresh",
        time: "CostAuditLastUse.twoLetFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoLetShared",
        time: "CostAuditLastUse.twoLetShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoLetSame",
        time: "CostAuditLastUse.twoLetSame.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoLetLast",
        time: "CostAuditLastUse.twoLetLast.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoLetUsesL",
        time: "CostAuditLastUse.twoLetUsesL.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoLetWhole",
        time: "CostAuditLastUse.twoLetWhole.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // The same through an indexed type, matched twice (SW-7120).
    Pair {
        f: "CostAuditLastUse.vecLet",
        time: "CostAuditLastUse.vecLet.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoFresh",
        time: "CostAuditLastUse.twoFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoShared",
        time: "CostAuditLastUse.twoShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twoSame",
        time: "CostAuditLastUse.twoSame.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.countSlotOf",
        time: "CostAuditLastUse.countSlotOf.time",
        args: |n| vec![format!("{{ slot = Some {}, n = 0 }}", array(n))],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.slotOfShared",
        time: "CostAuditLastUse.slotOfShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.slotOfFresh",
        time: "CostAuditLastUse.slotOfFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepSomeLet",
        time: "CostAuditLastUse.keepSomeLet.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.someLetFresh",
        time: "CostAuditLastUse.someLetFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keep3",
        time: "CostAuditLastUse.keep3.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.grow3Fresh",
        time: "CostAuditLastUse.grow3Fresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.grow4Fresh",
        time: "CostAuditLastUse.grow4Fresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepEither",
        time: "CostAuditLastUse.keepEither.time",
        args: |n| vec!["True".into(), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepEither",
        time: "CostAuditLastUse.keepEither.time",
        args: |n| vec!["False".into(), array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.eitherFresh",
        time: "CostAuditLastUse.eitherFresh.time",
        args: |n| vec!["True".into(), n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepApplied",
        time: "CostAuditLastUse.keepApplied.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.appliedFresh",
        time: "CostAuditLastUse.appliedFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepApplyNew",
        time: "CostAuditLastUse.keepApplyNew.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.lastOfShared",
        time: "CostAuditLastUse.lastOfShared.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.firstOfFresh",
        time: "CostAuditLastUse.firstOfFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepNested",
        time: "CostAuditLastUse.keepNested.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepTwice",
        time: "CostAuditLastUse.keepTwice.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.twiceFresh",
        time: "CostAuditLastUse.twiceFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepRotated",
        time: "CostAuditLastUse.keepRotated.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepRotatedB",
        time: "CostAuditLastUse.keepRotatedB.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.rotatedFresh",
        time: "CostAuditLastUse.rotatedFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepHandedSome",
        time: "CostAuditLastUse.keepHandedSome.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.handedSomeFresh",
        time: "CostAuditLastUse.handedSomeFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepHandedSomeLam",
        time: "CostAuditLastUse.keepHandedSomeLam.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepHandedSack",
        time: "CostAuditLastUse.keepHandedSack.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.handedSackFresh",
        time: "CostAuditLastUse.handedSackFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepBoxed",
        time: "CostAuditLastUse.keepBoxed.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.boxedFresh",
        time: "CostAuditLastUse.boxedFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepBoxedLeft",
        time: "CostAuditLastUse.keepBoxedLeft.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepInLambda",
        time: "CostAuditLastUse.keepInLambda.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.inLambdaFresh",
        time: "CostAuditLastUse.inLambdaFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepDeepHanded",
        time: "CostAuditLastUse.keepDeepHanded.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepDeepResult",
        time: "CostAuditLastUse.keepDeepResult.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepHandResult",
        time: "CostAuditLastUse.keepHandResult.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepHandResultRight",
        time: "CostAuditLastUse.keepHandResultRight.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepOuter",
        time: "CostAuditLastUse.keepOuter.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepFold",
        time: "CostAuditLastUse.keepFold.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepSwap",
        time: "CostAuditLastUse.keepSwap.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepCycle",
        time: "CostAuditLastUse.keepCycle.time",
        args: |n| vec![array(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.handResultFresh",
        time: "CostAuditLastUse.handResultFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.outerFresh",
        time: "CostAuditLastUse.outerFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.swapFresh",
        time: "CostAuditLastUse.swapFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.cycleFresh",
        time: "CostAuditLastUse.cycleFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.walkKeepFresh",
        time: "CostAuditLastUse.walkKeepFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.walkMoveFresh",
        time: "CostAuditLastUse.walkMoveFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.walkDeadFresh",
        time: "CostAuditLastUse.walkDeadFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.ignoringFresh",
        time: "CostAuditLastUse.ignoringFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.duoCaseFresh",
        time: "CostAuditLastUse.duoCaseFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.keepsLeftFresh",
        time: "CostAuditLastUse.keepsLeftFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.partialFresh",
        time: "CostAuditLastUse.partialFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdOtherFresh",
        time: "CostAuditLastUse.holdOtherFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdAfterFresh",
        time: "CostAuditLastUse.holdAfterFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdPassedFresh",
        time: "CostAuditLastUse.holdPassedFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdMatchFresh",
        time: "CostAuditLastUse.holdMatchFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdMatchAfterFresh",
        time: "CostAuditLastUse.holdMatchAfterFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdElseFresh",
        time: "CostAuditLastUse.holdElseFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdElseAfterFresh",
        time: "CostAuditLastUse.holdElseAfterFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdCalleeFresh",
        time: "CostAuditLastUse.holdCalleeFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdCalleeKeptFresh",
        time: "CostAuditLastUse.holdCalleeKeptFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdLiteralFresh",
        time: "CostAuditLastUse.holdLiteralFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.holdLiteralKeptFresh",
        time: "CostAuditLastUse.holdLiteralKeptFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.recNamedFresh",
        time: "CostAuditLastUse.recNamedFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.recLiteralFresh",
        time: "CostAuditLastUse.recLiteralFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.recIgnoredFresh",
        time: "CostAuditLastUse.recIgnoredFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.recHandedFresh",
        time: "CostAuditLastUse.recHandedFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.recTwiceFresh",
        time: "CostAuditLastUse.recTwiceFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.resultStepFresh",
        time: "CostAuditLastUse.resultStepFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.resultKeptFresh",
        time: "CostAuditLastUse.resultKeptFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.resultSplitFresh",
        time: "CostAuditLastUse.resultSplitFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.resultSplitKeptFresh",
        time: "CostAuditLastUse.resultSplitKeptFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.resultHandsFresh",
        time: "CostAuditLastUse.resultHandsFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditLastUse.resultHandsTwiceFresh",
        time: "CostAuditLastUse.resultHandsTwiceFresh.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
];

/// The definition named `name`.
fn def_named(session: &Session, name: &str) -> DefId {
    let defs = session.elab.kernel.env.defs();
    let at = (defs.iter())
        .position(|d| &**d.name() == name)
        .unwrap_or_else(|| panic!("no `{name}`"));
    DefId(at)
}

#[test]
fn array_changes_cost_1_at_a_last_use_and_a_copy_elsewhere() {
    with_pilot(Some(LAST_USE_SOURCE), |session| {
        for pair in LAST_USE {
            for s in samples(session, pair) {
                eprintln!(
                    "{}: counted {}, claimed {} ({})",
                    s.call, s.counted, s.claimed, s.breakdown
                );
            }
        }
        let mismatches = audit(session, LAST_USE);
        assert!(mismatches.is_empty(), "{mismatches:#?}");
        // Each verdict, with its reason.
        use stitchwort_elab::consume::Reason;
        let reasons = |name: &str| -> Vec<Reason> {
            // `NAME (lifted)`: the verdicts in the `match`es lifted out of
            // `NAME`, which the copy warning reports too (SW-7120).
            if let Some(base) = name.strip_suffix(" (lifted)") {
                let prefix = format!("CostAuditLastUse.{base}.%match");
                return (session.elab.kernel.env.def_ids())
                    .filter(|d| {
                        let name = session.elab.kernel.def(*d).name();
                        name.starts_with(&prefix) && !name.ends_with(".time")
                    })
                    .flat_map(|d| session.elab.consume_verdicts_of(d).expect("analysed"))
                    .map(|v| v.reason)
                    .collect();
            }
            let id = def_named(session, &format!("CostAuditLastUse.{name}"));
            (session
                .elab
                .consume_verdicts_of(id)
                .expect("analysed")
                .into_iter())
            .map(|v| v.reason)
            .collect()
        };
        let mut checked: Vec<(String, Vec<Reason>, Vec<Reason>)> = Vec::new();
        let mut check = |name: &str, want: &[Reason]| {
            checked.push((name.to_string(), reasons(name), want.to_vec()));
        };
        check("bumpAt", &[Reason::LastUse]);
        check("freshSet", &[Reason::Fresh]);
        check("tally", &[Reason::LastUse]);
        check("setThenRead", &[Reason::UsedLater]);
        check("bumpShared", &[Reason::UsedLater]);
        // The first push copies, the second is the last use and doesn't.
        check("pushTwo", &[Reason::UsedLater, Reason::LastUse]);
        check("captured", &[Reason::Captured]);
        check("setConstant", &[Reason::Constant]);
        // The array inside a parameter's `Some`, used once: in place, and
        // a caller using the `Option` again pays the copy (SW-7071).
        check("pushInto", &[Reason::LastUse]);
        check("keepAndPush", &[Reason::UsedLater]);
        // A walk down a list: its head is reached through a field of a
        // recursive constructor, whose path would grow each round, so the
        // group settles without constructor paths and `acc` stays in place
        // (SW-7071 review, B1).
        check(
            "pushEach",
            &[Reason::NotOwned, Reason::Fresh, Reason::LastUse],
        );
        // A call returning a record field of its argument relies on that
        // field, not on the whole record: another field read after it
        // copies nothing, the field itself read after it copies (SW-7073).
        check("growSack", &[Reason::Fresh]);
        check("growAndCount", &[Reason::LastUse]);
        check("growAndKeep", &[Reason::LiveRecord]);
        // A result holding an argument somewhere inside it (a record
        // literal, returned or bound by a `let`, a `Some`) or a part of one
        // (`crate.sack`): a path into the result is followed to the
        // argument's part it names, so the array itself, or the array at
        // `.sack.items`, is what a caller is charged (SW-7087). In place
        // either way, `Fresh` where what is passed isn't a variable.
        check("growWrapped", &[Reason::Fresh]);
        check("keepWrapped", &[Reason::UsedLater]);
        check("growLet", &[Reason::Fresh]);
        check("keepLet", &[Reason::UsedLater]);
        check("growCrate", &[Reason::Fresh]);
        check("countCrate", &[Reason::LastUse]);
        check("keepCrate", &[Reason::LiveRecord]);
        check("growSome", &[Reason::Fresh]);
        check("keepSome", &[Reason::UsedLater]);
        // Another field of the result is skipped (`r` used again doesn't
        // matter), but one array passed for both parameters is shared
        // (SW-7087 review, S1).
        check("growLeft", &[Reason::Fresh]);
        check("leftSame", &[Reason::UsedLater]);
        check("leftShared", &[Reason::UsedLater]);
        // The same bound with a `let` first: the variable keeps the call's
        // result places (SW-7095). The shared controls still copy.
        check("growLeftLet", &[Reason::Fresh]);
        check("leftLetShared", &[Reason::UsedLater]);
        check("leftLetSame", &[Reason::UsedLater]);
        check("growLeftLetUsesL", &[Reason::UsedLater]);
        check("growLeftLetAgain", &[Reason::LiveRecord]);
        check("growLeftLetWhole", &[Reason::LiveRecord]);
        check("growLeftLetBefore", &[Reason::Fresh]);
        // A field read from the variable, or matched out of it, relies
        // only on the sources placed there (SW-7108).
        check("growLeftProj", &[Reason::LastUse]);
        check("leftProjShared", &[Reason::UsedLater]);
        check("growLeftProjUsesL", &[Reason::UsedLater]);
        check("growLeftProjAgain", &[Reason::LiveRecord]);
        check("growLeftPat", &[Reason::LastUse]);
        check("leftPatShared", &[Reason::UsedLater]);
        check("growLeftPatUsesL", &[Reason::UsedLater]);
        // A `let` bound to a record literal or a constructor application:
        // the same per-field precision (SW-7107).
        check("growLeftRec", &[Reason::Fresh]);
        check("leftRecShared", &[Reason::UsedLater]);
        check("leftRecSame", &[Reason::UsedLater]);
        check("growLeftRecUsesL", &[Reason::UsedLater]);
        check("growLeftRecAgain", &[Reason::LiveRecord]);
        check("growLeftRecWhole", &[Reason::LiveRecord]);
        check("growLeftRecBefore", &[Reason::Fresh]);
        check("walkKeep", &[Reason::LiveRecord]);
        check("walkMove", &[Reason::Fresh, Reason::Fresh]);
        check("walkDead", &[Reason::Fresh, Reason::Fresh]);
        check("pushIgnoring", &[Reason::LastUse]);
        check("growDuoCase", &[Reason::LiveRecord]);
        check("pushKeepsLeft", &[Reason::UsedLater]);
        check("pushPartial", &[Reason::UsedLater]);
        check("growTwoLet", &[Reason::LastUse]);
        check("twoLetShared", &[Reason::UsedLater]);
        check("twoLetSame", &[Reason::UsedLater]);
        check("growTwoLetUsesL", &[Reason::UsedLater]);
        check("growTwoLetWhole (lifted)", &[Reason::LiveRecord]);
        check("growVecLet (lifted)", &[Reason::NotOwned]);
        check("twoSame", &[Reason::UsedLater]);
        check("twoShared", &[Reason::UsedLater]);
        // A record field then a constructor's, and a `let`-bound `Some`
        // (S2).
        check("countSlotOf", &[Reason::LastUse]);
        check("slotOfShared", &[Reason::UsedLater]);
        check("keepSomeLet", &[Reason::UsedLater]);
        // The cap: three steps deep in a result is exact, four a part,
        // a copy wherever it comes from (`MAX_PLACE`).
        check("grow3", &[Reason::Fresh]);
        check("keep3", &[Reason::UsedLater]);
        check("grow4", &[Reason::NotOwned]);
        // An argument at either field by the arm: both are relied on,
        // whichever arm runs, so the shared one is charged.
        check("keepEither", &[Reason::UsedLater, Reason::Fresh]);
        // A lambda returning its own parameter returns what the callee
        // handed it, here the caller's argument; one returning a new array
        // returns something fresh (SW-7094).
        check("keepApplied", &[Reason::UsedLater]);
        check("appliedFresh", &[Reason::Fresh]);
        check("keepApplyNew", &[Reason::Fresh]);
        check("keepLastOf", &[Reason::UnknownCallback]);
        check("keepFirstOf", &[Reason::UsedLater]);
        check("firstOfFresh", &[Reason::Fresh]);
        check("keepNested", &[Reason::UsedLater]);
        check("keepTwice", &[Reason::UsedLater]);
        check("twiceFresh", &[Reason::Fresh]);
        // A fold moving fields round: after two calls `.a` holds what
        // started in `.c`, so the result's fixed point is over all of it,
        // not just `.a` (SW-7094 review, B1); one call is the control.
        check("growRotated", &[Reason::Fresh]);
        check("keepRotated", &[Reason::UsedLater]);
        check("keepRotatedB", &[Reason::UsedLater]);
        // A callback's parameter holding the caller's argument at a
        // position (`f (Some a)`, `f { inner = duo, .. }`): the callback's
        // path into its parameter goes on into the argument past that
        // position, not from its top (SW-7093). Checked all at once below,
        // with their times.
        let mut positioned: Vec<String> = Vec::new();
        for (name, want) in [
            ("growHandedSome", &[Reason::Fresh][..]),
            ("keepHandedSome", &[Reason::UsedLater]),
            ("keepHandedSomeLam", &[Reason::UsedLater]),
            ("growHandedSack", &[Reason::Fresh]),
            ("keepHandedSack", &[Reason::UsedLater]),
            ("keepBoxed", &[Reason::UsedLater]),
            ("keepInLambda", &[Reason::UsedLater]),
            ("growBoxedLeft", &[Reason::Fresh]),
            ("keepBoxedLeft", &[]),
        ] {
            check(name, want);
        }
        // Each array the shapes change is in place in the callee.
        let mut not_in_place: Vec<String> = Vec::new();
        for name in ["pushSlot", "pushState", "pushTwin", "pushPoly", "pushSide"] {
            let got = reasons(name);
            if !got.iter().all(|r| r.in_place()) {
                not_in_place.push(format!("{name}: {got:?}"));
            }
        }
        // A named function passed to one that keeps the array: read as
        // `x => bumpFirst x`, each call charged the copy.
        check("bumpKept", &[Reason::UnknownCallback]);
        // A record returned from a lifted `match` given both it and the
        // array it holds: unshared once the call lets go of the array, so
        // the caller's change is in place; the control returns the array
        // twice (SW-7142).
        check("resultStepFresh", &[Reason::Fresh, Reason::Fresh]);
        check("resultKeptFresh", &[Reason::NotOwned, Reason::Fresh]);
        // A field that may be shared doesn't make the other one so.
        check("resultSplitFresh", &[Reason::Fresh]);
        check("resultSplitKeptFresh", &[Reason::NotOwned]);
        // A callback's result may hold anything the callee handed it.
        check("resultHandsFresh", &[Reason::UsedLater]);
        check("resultHandsTwiceFresh", &[Reason::UsedLater]);
        // So may a function read from a record and applied.
        check("resultFieldFresh", &[Reason::UsedLater]);
        check("resultBothFresh", &[Reason::UsedLater]);
        // Show every checked definition's verdict and reason when any
        // differs, so a lane sees all mismatches in one run.
        let mut wrong: Vec<String> = Vec::new();
        let mut report: Vec<String> = Vec::new();
        for (name, got, want) in &checked {
            let line = format!("{name}: {got:?} (want {want:?})");
            if got != want {
                wrong.push(line.clone());
            }
            report.push(line);
        }
        for line in &not_in_place {
            wrong.push(format!("{line} (want all in place)"));
            report.push(format!("{line} (want all in place)"));
        }
        assert!(
            wrong.is_empty(),
            "verdict mismatches:\n{}\nall checked:\n{}",
            wrong.join("\n"),
            report.join("\n")
        );
        ensure_time(session, "CostAuditLastUse.bumpKept.time");
        let copied = time(
            session,
            &format!("CostAuditLastUse.bumpKept.time {}", array(20)),
        );
        let small = time(
            session,
            &format!("CostAuditLastUse.bumpKept.time {}", array(0)),
        );
        assert_eq!(copied - small, 20, "the copy of 20 elements");
        // Linear where it was quadratic: `scan` of 20 numbers.
        ensure_time(session, "CostAuditLastUse.scan.time");
        let twenty = time(
            session,
            &format!("CostAuditLastUse.scan.time {}", numbers(20)),
        );
        let forty = time(
            session,
            &format!("CostAuditLastUse.scan.time {}", numbers(40)),
        );
        assert!(forty < 2 * twenty + 10, "scan: {twenty} then {forty}");
        // The positioned callbacks' times charge the copy the machine makes
        // (20 elements), and none for the part the callee built (the
        // machine cases in the next test).
        for (name, copied) in [
            ("keepHandedSome", 20),
            ("keepHandedSomeLam", 20),
            ("keepHandedSack", 20),
            ("keepBoxed", 20),
            ("keepInLambda", 20),
            ("keepBoxedLeft", 0),
            // A callback's result placed past the cap and read back up
            // (`x.a`), handed over and returned: no exact position, so a
            // copy (SW-7093 review, B1 and B2).
            ("keepDeepHanded", 20),
            ("keepDeepResult", 20),
            // A callback's result handed at a position; a positioned
            // callback passed on; the handed value moved round a fold,
            // a recursive call and a cyclic callback.
            ("keepHandResult", 20),
            ("keepHandResultRight", 0),
            ("keepOuter", 20),
            ("keepFold", 20),
            ("keepSwap", 20),
            ("keepCycle", 20),
            // A call's result bound with a `let` keeps its places: the
            // array's last use is in place, a later use copies (SW-7095).
            ("leftLetLast", 0),
            ("leftLetShared", 20),
            ("leftLetSame", 20),
            ("leftProjLast", 0),
            ("leftProjShared", 20),
            ("leftPatLast", 0),
            ("leftPatShared", 20),
            ("leftRecLast", 0),
            ("leftRecShared", 20),
            ("leftRecSame", 20),
            ("twoLetLast", 0),
            ("twoLetShared", 20),
            ("twoLetSame", 20),
        ] {
            let time_at = |session: &mut Session, n| {
                let call = format!("CostAuditLastUse.{name}.time {}", array(n));
                time(session, &call)
            };
            let grown = time_at(session, 20) - time_at(session, 0);
            if grown != copied {
                positioned.push(format!("{name}.time grows by {grown}, not {copied}"));
            }
        }
        assert!(positioned.is_empty(), "{positioned:#?}");
    });
}

/// The copy check (docs/proposals/array-costs.md §2, check 3): a function
/// whose time charges no copy makes none on the machine, and one whose
/// time charges a copy makes one. This is what ties a `set` charged 1 to
/// what the runtime does.
// Compares the machine with the expected answer listed beside each call,
// not with the analysis, so a new case here can't fail before a fix; the
// verdict and time-growth checks above are what show a fix.
#[test]
fn a_time_that_charges_no_copy_makes_none_on_the_machine() {
    let cases = [
        ("(freshSet 50).size", false),
        ("bumpFresh 50", false),
        ("tallyFresh (List.range 0 50)", false),
        ("scan (List.range 0 50)", false),
        ("markAll (List.range 0 50)", false),
        ("setThenRead (Array.replicate 50 0) 3", true),
        ("bumpShared (Array.replicate 50 0)", true),
        ("captured (Array.replicate 50 0) (List.range 0 50)", true),
        // One copy, the first push's; the second is the last use.
        ("pushTwo 50", true),
        ("setConstant 1", true),
        ("bumpKept (Array.replicate 50 0)", true),
        ("pushSomeFresh 50", false),
        ("pushSomeShared (Array.replicate 50 0)", true),
        ("pushNoneShared 50", false),
        ("slotFresh 50", false),
        ("slotShared (Array.replicate 50 0)", true),
        ("stateFresh 50", false),
        ("stateShared (Array.replicate 50 0)", true),
        ("twinFresh 50", false),
        ("twinShared (Array.replicate 50 0)", true),
        ("polyFresh 50", false),
        ("polyShared (Array.replicate 50 0)", true),
        ("sideFresh 50", false),
        ("sideShared (Array.replicate 50 0) 50", true),
        // A Prop `if` (`Decidable.elim` with lambda arms) is lowered to a
        // branch on its test, building no closures for the arms, so its
        // arm changes the array in place, as a Bool `if`'s does.
        ("pushUnlessBigFresh 50", false),
        ("pushUnlessBigShared (Array.replicate 50 0)", true),
        ("stepSomeFresh 50", false),
        ("sackFresh 50", false),
        (
            "growAndCount { items = Array.replicate 50 0, count = 0 }",
            false,
        ),
        ("sackShared (Array.replicate 50 0)", true),
        ("wrappedFresh 50", false),
        ("keepWrapped (Array.replicate 50 0)", true),
        ("letFresh 50", false),
        ("keepLet (Array.replicate 50 0)", true),
        ("crateFresh 50", false),
        (
            "countCrate { sack = { items = Array.replicate 50 0, count = 0 }, tag = 0 }",
            false,
        ),
        ("crateShared (Array.replicate 50 0)", true),
        ("someFresh 50", false),
        ("keepSome (Array.replicate 50 0)", true),
        // A path to another field of a call's result skips what sits
        // there: `r` used again leaves `.left` in place, but the same
        // array passed for both is shared (SW-7087 review, S1).
        ("leftFresh 50", false),
        (
            "growLeft (Array.replicate 50 0) (Array.replicate 50 0)",
            false,
        ),
        ("leftShared (Array.replicate 50 0)", true),
        ("leftSame (Array.replicate 50 0)", true),
        // The same through a `let` (SW-7095).
        ("leftLetFresh 50", false),
        (
            "growLeftLet (Array.replicate 50 0) (Array.replicate 50 0)",
            false,
        ),
        ("leftLetLast (Array.replicate 50 0)", false),
        ("leftLetShared (Array.replicate 50 0)", true),
        ("leftLetSame (Array.replicate 50 0)", true),
        ("leftLetUsesL 50", true),
        ("leftLetAgain 50", true),
        ("leftLetWhole 50", true),
        ("leftLetBefore 50", false),
        // A field read from the `let` variable, or matched out of it
        // (SW-7108).
        ("leftProjFresh 50", false),
        ("leftProjLast (Array.replicate 50 0)", false),
        ("leftProjShared (Array.replicate 50 0)", true),
        ("leftProjUsesL 50", true),
        ("leftProjAgain 50", true),
        ("leftPatFresh 50", false),
        ("leftPatLast (Array.replicate 50 0)", false),
        ("leftPatShared (Array.replicate 50 0)", true),
        ("leftPatUsesL 50", true),
        // A `let` bound to a record literal or a constructor application
        // (SW-7107).
        ("leftRecFresh 50", false),
        ("leftRecLast (Array.replicate 50 0)", false),
        ("leftRecShared (Array.replicate 50 0)", true),
        ("leftRecSame (Array.replicate 50 0)", true),
        ("leftRecUsesL 50", true),
        ("leftRecAgain 50", true),
        ("leftRecWhole 50", true),
        ("leftRecBefore 50", false),
        ("twoLetFresh 50", false),
        ("twoLetLast (Array.replicate 50 0)", false),
        ("twoLetShared (Array.replicate 50 0)", true),
        ("twoLetSame (Array.replicate 50 0)", true),
        ("twoLetUsesL 50", true),
        ("twoLetWhole 50", true),
        ("vecLet 50", true),
        ("twoFresh 50", false),
        ("twoShared (Array.replicate 50 0)", true),
        ("twoSame (Array.replicate 50 0)", true),
        // A record field, then a constructor's (S2).
        ("slotOfFresh 50", false),
        (
            "countSlotOf { slot = Some (Array.replicate 50 0), n = 0 }",
            false,
        ),
        ("slotOfShared (Array.replicate 50 0)", true),
        ("someLetFresh 50", false),
        ("keepSomeLet (Array.replicate 50 0)", true),
        // Three steps deep is placed exactly; four is past the cap, so
        // `grow4` charges a copy the machine doesn't make (an overcharge).
        ("grow3Fresh 50", false),
        ("keep3 (Array.replicate 50 0)", true),
        ("grow4Fresh 50", false),
        // An argument at either field, by the arm taken.
        ("eitherFresh True 50", false),
        ("keepEither True (Array.replicate 50 0)", true),
        ("keepEither False (Array.replicate 50 0)", false),
        // A lambda returning its own parameter (SW-7094).
        ("keepApplied (Array.replicate 50 0)", true),
        ("appliedFresh 50", false),
        ("keepApplyNew (Array.replicate 50 0)", false),
        // The list still holds the array the fold returns, so the time
        // charges a copy; the optimised program, in which nothing of
        // `keepLastOf` is left, makes none: an overcharge (SW-7897).
        ("lastOfShared (Array.replicate 50 0)", false),
        ("keepFirstOf [] (Array.replicate 50 0)", true),
        ("firstOfFresh 50", false),
        ("keepNested (Array.replicate 50 0)", true),
        ("keepTwice (Array.replicate 50 0)", true),
        ("twiceFresh 50", false),
        ("keepRotated (Array.replicate 50 0)", true),
        ("keepRotatedB (Array.replicate 50 0)", true),
        ("rotatedFresh 50", false),
        // A callback handed the caller's argument at a position (SW-7093).
        ("keepHandedSome (Array.replicate 50 0)", true),
        ("handedSomeFresh 50", false),
        ("keepHandedSomeLam (Array.replicate 50 0)", true),
        ("keepHandedSack (Array.replicate 50 0)", true),
        ("handedSackFresh 50", false),
        ("keepBoxed (Array.replicate 50 0)", true),
        ("boxedFresh 50", false),
        ("keepBoxedLeft (Array.replicate 50 0)", false),
        ("keepInLambda (Array.replicate 50 0)", true),
        ("inLambdaFresh 50", false),
        // A callback's result cut off past the cap (SW-7093 review, B1, B2),
        // and handed values at positions moved round (S1).
        ("keepDeepHanded (Array.replicate 50 0)", true),
        ("keepDeepResult (Array.replicate 50 0)", true),
        ("keepHandResult (Array.replicate 50 0)", true),
        ("keepHandResultRight (Array.replicate 50 0)", false),
        ("handResultFresh 50", false),
        ("keepOuter (Array.replicate 50 0)", true),
        ("outerFresh 50", false),
        ("keepFold (Array.replicate 50 0)", true),
        ("keepSwap (Array.replicate 50 0)", true),
        ("swapFresh 50", false),
        ("keepCycle (Array.replicate 50 0)", true),
        ("cycleFresh 50", false),
        // A loop through a `let`-bound record, passing its field on
        // (SW-7124): the push copies while the field is read again.
        ("walkKeepFresh 50", true),
        ("walkMoveFresh 50", false),
        // A parameter the callee never reads gets nothing at run time
        // (`dead_params`), so a variable passed for it is no use; one the
        // callee only scrutinises is read (SW-7124).
        ("walkDeadFresh 50", false),
        ("ignoringFresh 50", false),
        ("duoCaseFresh 50", true),
        // A lambda capturing the record keeps its other field, which holds
        // the array (SW-7124 review, B1). So the time charges a copy; the
        // optimiser inlines the callee and never builds the record, whose
        // other field nothing reads, so the charge is an overcharge
        // (SW-7897).
        ("keepsLeftFresh 50", false),
        // Only a call with all its arguments drops one; the optimiser
        // removes this partial application, so the charge is an
        // overcharge (S1).
        ("partialFresh 50", false),
        // A record built from the array before a branch holds it only in
        // the arms that use the record: the runtime drops it as another
        // arm starts, so that arm's `set` makes no copy (SW-7131); a use
        // in the same arm, a lambda, or a call still holds it.
        ("holdOtherFresh 50", false),
        ("holdAfterFresh 50", true),
        ("holdPassedFresh 50", true),
        // (The lambda control has no pair: `f.time` can't count a call of a
        // `let`-bound function; only the machine side is checked.)
        ("holdLambdaFresh 50", true),
        // The same through a lifted `match`, whose helper reads the record's
        // fields from its parameters and drops the record as the arm with
        // the `set` starts, and through a function that does the same, given
        // the record by name or as a literal; the controls read the record
        // after the `set`.
        ("holdMatchFresh 50", false),
        ("holdMatchAfterFresh 50", true),
        ("holdElseFresh 50", false),
        ("holdElseAfterFresh 50", true),
        ("holdCalleeFresh 50", false),
        ("holdCalleeKeptFresh 50", true),
        ("holdLiteralFresh 50", false),
        ("holdLiteralKeptFresh 50", true),
    ];
    // The same through a recursive callee, which the optimiser doesn't
    // inline, so the call whose parameter it drops is really made (the
    // callee named must be in the lowered program, as itself or as a copy
    // specialised to a callback, `resultHands[0]`; of a mutual pair either
    // may be inlined into the other, which is then the one called, so they
    // are named `a|b` and one must be there). It lets go of the
    // record only if it reads it somewhere: one it only hands on to itself
    // holds it through the call, by the time's count: the machine may make no
    // copy where the time charges one, as in three cases below.
    let recursive = [
        ("recNamedFresh 50", false, "recDrops"),
        ("recLiteralFresh 50", false, "recDrops"),
        ("recMutualFresh 50", false, "recPing|recPong"),
        // A callee that never reads the record holds it through the call,
        // so the time charges a copy. The optimised program makes none:
        // this call's count is the literal 0 and only `n` of its result is
        // read, and nothing in the program calls `recIgnores` but itself.
        // An overcharge, and no longer a test of the call (SW-7897).
        ("recIgnoredFresh 50", false, "recIgnores"),
        // The record, and in `recTwiceFresh` the array passed twice, is given
        // up by the caller with the call, and by the callee's arm before it
        // changes the array: overcharges too (SW-9254).
        ("recHandedFresh 50", false, "recHandsOn"),
        ("recHandedLiteralFresh 50", true, "recHandsOn"),
        ("recTwiceFresh 50", false, "recTwice"),
        // A result built in a lifted `match` given both the array and a
        // record holding it: the record it returns is unshared once the
        // call has let go of the array; the control returns the array
        // twice.
        ("resultStepFresh 50", false, "resultStep"),
        ("resultKeptFresh 50", true, "resultKept"),
        // A result one field of which may be shared (a list built by an
        // unknown callee): the other field's array is unshared; the
        // control's shared field holds that array.
        ("resultSplitFresh 50", false, "resultSplit"),
        ("resultSplitKeptFresh 50", true, "resultSplitKept"),
        // The array handed to a callback whose result is returned beside
        // the record holding it (or the array itself): the result holds
        // it twice (SW-7142 review, B1).
        ("resultHandsFresh 50", true, "resultHands"),
        ("resultHandsTwiceFresh 50", true, "resultHandsTwice"),
        // The same through a function read from a record and applied
        // (`cb.f c`, `s.f c`); no pair: `.time` can't call a function
        // from data (SW-7142 review, B2).
        ("resultFieldFresh 50", true, "resultField"),
        ("resultBothFresh 50", true, "resultBoth"),
    ];
    let cases = (cases.into_iter().map(|(call, copies)| (call, copies, None))).chain(
        recursive
            .into_iter()
            .map(|(call, copies, callee)| (call, copies, Some(callee))),
    );
    let mut made_all = Vec::new();
    for (call, copies, callee) in cases {
        let source = format!(
            "{}\ndef main (): {{IO}} () := IO.print (Show.toText ({call}))\n",
            LAST_USE_SOURCE.replace(
                "import Std (Array, Bool, List, Nat, Option)",
                "import Std (Array, Bool, List, Nat, Option, Show)"
            )
        );
        let made = stitchwort_driver::driver::with_stack(STACK, move || {
            let mut session = Session::for_stack(STACK);
            session.use_test_std_cache();
            if let Err(errors) = session.load("last-use.sw", &source) {
                panic!("doesn't load: {errors:#?}");
            }
            let main = session.main().expect("`main` has the right type");
            let program = stitchwort_rt::lower_main(
                &session.elab.ev(),
                session.elab.options.limits,
                main.term(),
                main.row,
            )
            .expect("lowers");
            if let Some(callee) = callee {
                let is_global = |callee: &str| {
                    let name = format!("CostAuditLastUse.{callee}");
                    (program.globals.iter()).any(|g| {
                        g.name
                            .strip_prefix(&name)
                            .is_some_and(|variant| variant.is_empty() || variant.starts_with('['))
                    })
                };
                assert!(
                    callee.split('|').any(is_global),
                    "`{callee}` isn't a function of the lowered program: it was inlined"
                );
            }
            stitchwort_rt::reset_array_copies();
            let mut output = Vec::new();
            stitchwort_rt::run_main(
                &program,
                stitchwort_rt::Limits::from_core(session.elab.options.limits),
                &mut "".as_bytes(),
                &mut output,
            )
            .expect("runs");
            stitchwort_rt::array_copies().count
        });
        eprintln!("`{call}`: {made} copies");
        made_all.push((call, made, copies));
    }
    for (call, made, copies) in made_all {
        assert_eq!(made > 0, copies, "`{call}` made {made} copies");
    }
}

/// The pilot's `revNaive.time` written by hand with its base case one
/// short: every count is then one more than it claims.
const OFF_BY_ONE: &str = "namespace CostAuditOffByOne

import Std (List, Nat)
import CostPilot.Lists (revNaive)

def revNaiveTime: List a → Nat
  | [] => 0
  | [x, ..xs] => revNaiveTime xs + List.append.time (revNaive xs) [x] + 1
";

#[test]
fn the_audit_catches_a_time_function_off_by_one() {
    with_pilot(Some(OFF_BY_ONE), |session| {
        let wrong = [Pair {
            f: "CostPilot.Lists.revNaive",
            time: "CostAuditOffByOne.revNaiveTime",
            args: |n| vec![numbers(n)],
            audited: true,
        }];
        let mismatches = audit(session, &wrong);
        assert_eq!(mismatches.len(), SIZES.len(), "{mismatches:#?}");
        for m in &mismatches {
            assert_eq!(m.counted, m.claimed + 1, "{m:?}");
        }
    });
}

/// `List.append [1] []` is two calls, and an evaluation outside
/// `count_calls` leaves nothing for the next count.
#[test]
fn only_full_calls_inside_the_count_are_counted() {
    with_pilot(None, |session| {
        let (n, _) = count(session, "Std.List.append ([1]: List Nat) ([]: List Nat)");
        assert_eq!(n, 2);
        let term = elaborate(session, "Std.List.reverse ([1, 2]: List Nat)");
        let g = &session.elab.ev();
        reference::eval(g, &[], &term).unwrap();
        let (_, calls) = reference::count_calls(|| ());
        assert_eq!(calls.total(), 0);
    });
}

/// An effect-row eliminator is free only as the runtimes specialise it:
/// applied to exactly its parameters at the empty row. Over-applied (a
/// `doneIn` of a function, given its argument too) or at another row, the
/// derivation refuses it rather than charge nothing. A program can't name
/// the eliminators, so this calls the check directly.
#[test]
fn a_row_eliminator_is_free_only_at_the_empty_row_and_exact_arity() {
    use stitchwort_core::registry::Builtin;
    with_pilot(None, |session| {
        let (done, empty) = {
            let g = session.elab.ev();
            let registry = g.env.registry();
            let (d, c) = registry.ctor(Builtin::RowEmpty).unwrap();
            (
                registry.def(Builtin::DoneIn).unwrap(),
                Term::Ctor(d, c, Vec::new()),
            )
        };
        let nat = elaborate(session, "Nat");
        let five = elaborate(session, "(5: Nat)");
        let function = elaborate(session, "Nat → Nat");
        let bump = elaborate(session, "(k: Nat) => k + 1");
        let rows = session.elab.pure_glue_rows(done, &[&nat, &empty, &five]);
        assert_eq!(rows, Ok(vec![false, true, false]));
        let over = session
            .elab
            .pure_glue_rows(done, &[&function, &empty, &bump, &five]);
        assert!(
            over.as_ref().is_err_and(|why| why.contains("4 arguments")),
            "{over:?}"
        );
        let other_row = Term::Var(0);
        let generic = session
            .elab
            .pure_glue_rows(done, &[&nat, &other_row, &five]);
        assert!(
            generic
                .as_ref()
                .is_err_and(|why| why.contains("isn't the pure one")),
            "{generic:?}"
        );
    });
}

/// Functions that can only fail (D3880), timed up to their first failure.
/// `numbers n` is `[0, …, n - 1]` and `small` fails from 3 on, so sizes 0
/// to 2 succeed and 5 and 20 fail part-way, at the fourth element.
const FAIL_SOURCE: &str = "namespace CostAuditFail

import Std (Abort, Fail, List, Nat, Option)

def need1 (o: Option Nat): {Fail} Nat := Fail.need o \"none\"

def small (n: Nat): {Fail} Nat := if n < 3 then n + 1 else Fail.fail \"too big: ${n}\"

def allSmall (xs: List Nat): {Fail} List Nat := xs.map small

def allSmallLambda (xs: List Nat): {Fail} List Nat := xs.map (x => if x < 3 then x * 2 else Fail.fail \"big\")

def sumSmall (xs: List Nat): {Fail} Nat :=
  let ys := allSmall xs
  ys.foldLeft 0 (a y => a + y)

def addAll: List Nat → {Fail} Nat
  | [] => Fail.fail \"empty\"
  | [x] => small x
  | [x, ..xs] => small x + addAll xs

def keepBig (xs: List Nat): {Fail} List Nat := xs.filter (x => small x > 1)

def lastSmall (xs: List Nat): {Fail} Nat := xs.foldLeft 0 (acc x => small x)

def giveUp (n: Nat): {Abort} Nat := if n < 3 then n else Abort.abort()

def mapWith (f: Nat → {Fail} Nat) (xs: List Nat): {Fail} List Nat := xs.map f

def mapOver (f: Nat → {e} Nat) (xs: List Nat): {e} List Nat := xs.map f

def mapAll (f: Nat → {e} Nat): List Nat → {e} List Nat := mapOver f

def allSmallPointFree: List Nat → {Fail} List Nat := mapOver small
";

const FAIL_SHAPES: &[Pair] = &[
    Pair {
        f: "CostAuditFail.need1",
        time: "CostAuditFail.need1.time",
        args: |n| {
            vec![if n % 2 == 0 {
                "(None: Option Nat)".into()
            } else {
                format!("(Some {n})")
            }]
        },
        audited: true,
    },
    Pair {
        f: "CostAuditFail.small",
        time: "CostAuditFail.small.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.allSmall",
        time: "CostAuditFail.allSmall.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.allSmallLambda",
        time: "CostAuditFail.allSmallLambda.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.sumSmall",
        time: "CostAuditFail.sumSmall.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.addAll",
        time: "CostAuditFail.addAll.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.keepBig",
        time: "CostAuditFail.keepBig.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.lastSmall",
        time: "CostAuditFail.lastSmall.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.giveUp",
        time: "CostAuditFail.giveUp.time",
        args: |n| vec![n.to_string()],
        audited: true,
    },
    // `map` at the `Fail` row, by its own time there.
    Pair {
        f: "Std.List.map {} CostAuditFail.small",
        time: "Std.List.map.failTime {} CostAuditFail.small CostAuditFail.small.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.mapWith CostAuditFail.small {}",
        time: "CostAuditFail.mapWith.time CostAuditFail.small {} CostAuditFail.small.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    // Function values at a failing row: a constant calling `mapOver` at
    // `Fail`, and `mapAll.failTime`, whose eta parameter `xs` comes
    // before `f`'s cost parameter.
    Pair {
        f: "CostAuditFail.allSmallPointFree",
        time: "CostAuditFail.allSmallPointFree.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
    Pair {
        f: "CostAuditFail.mapAll CostAuditFail.small {}",
        time: "CostAuditFail.mapAll.failTime CostAuditFail.small {} CostAuditFail.small.time",
        args: |n| vec![numbers(n)],
        audited: true,
    },
];

#[test]
fn a_failing_functions_time_counts_its_calls_up_to_the_failure() {
    with_pilot(Some(FAIL_SOURCE), |session| {
        for pair in FAIL_SHAPES {
            for s in samples(session, pair) {
                eprintln!(
                    "{}: counted {}, claimed {} ({})",
                    s.call, s.counted, s.claimed, s.breakdown
                );
            }
        }
        let mismatches = audit(session, FAIL_SHAPES);
        assert!(mismatches.is_empty(), "{mismatches:#?}");
        // A failure stops the count: the third element's call fails and
        // the rest of the list costs nothing.
        let at = |session: &mut Session, call: &str| {
            time(session, &format!("CostAuditFail.allSmall.time {call}"))
        };
        // Sixteen elements, since the failure's message costs as much as twelve.
        let zeros = ["0"; 15].join(", ");
        assert!(at(session, &format!("[5, {zeros}]")) < at(session, &format!("[0, {zeros}]")));
        assert_eq!(
            at(session, "[0, 5, 0]"),
            at(session, "[0, 5, 0, 0, 0, 0, 0]")
        );
    });
}

/// A row with an ability that may resume has no time function, and a
/// row eliminator there isn't free.
#[test]
fn a_resumable_ability_has_no_time() {
    with_pilot(
        Some(
            "namespace CostAuditResume

import Std (IO, List, Nat)

def shout (n: Nat): {IO} Nat := (IO.print \"x\"; n)

def shoutAll (xs: List Nat): {IO} List Nat := xs.map shout
",
        ),
        |session| {
            for owner in ["CostAuditResume.shout", "CostAuditResume.shoutAll"] {
                let made = session.elab.make_time(owner);
                assert!(
                    made.as_ref()
                        .is_err_and(|d| format!("{d:?}").contains("may resume")),
                    "{owner}: {made:?}"
                );
            }
        },
    );
}

const BOUND_LINES: &str = "namespace CostBoundLines

import Std (List, Nat, Cost, Ord, Set)
import Std.Cost (O)

def app (xs ys: List Nat): List Nat := List.append xs ys

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctOpen ∀ (c: Nat):
    distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compareTime := a b => c := ?

theorem distinctCheap ∀ (c: Nat):
    distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ c := ?

theorem appConstant: app.time ∈ O (1) where xs := [] := Cost.ofLe _ _ 0 2 (ys => byComputing)

theorem appOpen: app.time ∈ O (n) where n := xs.length, ys := [] := ?
";

/// Hover's and `doc`'s line for each bound: a `where` entry that fixes a
/// parameter is shown after `with`, a bound under the theorem's own `∀`
/// (the pilot's `mapLinear`) is shown, one whose proof is a `?` doesn't
/// say proved, and the bounded function's `auto` parameter, which the
/// statement takes as its own, doesn't hide the bound. A cost a `where`
/// bounds (`compare costs ≤ c`; the pilot's `mapLinear` has `f costs ≤ k`)
/// is shown after `when`.
#[test]
fn bound_lines_show_fixed_parameters_and_open_proofs() {
    with_pilot(Some(BOUND_LINES), |session| {
        let bounds = stitchwort_driver::cost_bounds::time_bounds(&session.elab);
        assert_eq!(
            bounds.get("CostBoundLines.app"),
            Some(&vec![
                "time O(1), with xs = [], proved".to_string(),
                "time O(n), n = xs.length, with ys = [], not yet proved (a `?`)".to_string(),
            ])
        );
        assert_eq!(
            bounds.get("CostBoundLines.distinct"),
            Some(&vec![
                "time O(n * n.log2), n = xs.length, with compareTime = a b => c, not yet proved (a `?`)"
                    .to_string(),
                "time O(n * n.log2), n = xs.length, when compare costs ≤ c, not yet proved (a `?`)"
                    .to_string(),
            ])
        );
        assert_eq!(
            bounds.get("Std.List.map"),
            Some(&vec![
                "time O(xs.sumBy fTime + n), n = xs.length, proved".to_string(),
                "time O(n), n = xs.length, when f costs ≤ k, proved".to_string(),
            ])
        );
        assert_eq!(
            bounds.get("CostPilot.Lists.revNaive"),
            Some(&vec!["time O(n * n), n = xs.length, proved".to_string()])
        );
    });
}

const FACT_SOURCE: &str = "namespace CostAuditFact

import Std (Fail, IO, List, Nat, Show)
import Std.Effect (alwaysUnit)

def small (n: Nat): {Fail} Nat := if n < 3 then n else Fail.fail \"too big\"

def addSmall (n: Nat): {Fail} Nat :=
  let x := small n
  x + x

def walk: List Nat → {Fail} Nat
  | [] => 0
  | [x, ..rest] =>
    let y := small x
    walk rest

def walkLate: List Nat → {Fail} Nat
  | [] => 0
  | [x, ..rest] =>
    let y := walkLate rest
    small y

theorem unitAlways (n: Nat): Std.Effect.Always (x => Unit) (small n) := alwaysUnit (small n)

def twice (f: () → {e} Nat): {e} Nat :=
  let x := f ()
  let y := f ()
  x + y

def addTo (f: () → {Fail | e} Nat): {Fail | e} Nat :=
  let x := small 2
  let y := f ()
  x + y

def positive (n: Nat): {Fail, Partial} Nat := if n == 0 then Fail.fail \"zero\" else n

def main (): {IO} () :=
  IO.print (Show.toText [
    Fail.toOption (() => addSmall 1),
    Fail.toOption (() => addSmall 4),
    Fail.toOption (() => walk [0, 1, 2]),
    Fail.toOption (() => walk [1, 7]),
    Fail.toOption (() => twice (() => small 2)),
    Fail.toOption (() => twice (() => small 3)),
    Some (twice (() => 5)),
    Fail.toOption (() => addTo (() => small 1)),
    Fail.toOption (() => addTo (() => small 3))])

def mainPartial (): {IO, Fail, Partial} () :=
  IO.print (Show.toText [addTo (() => positive 4), addTo (() => small 0)])
";

/// A copy of `plain` admitted as `key`, with each `Effect.bind op res a b
/// comp (x => body)` in its body made `Effect.bindAlways op res a b (x =>
/// Unit) comp (alwaysUnit comp) (x fact => body)`, and its calls of itself
/// made calls of the copy: what stage 3 of
/// docs/proposals/effectful-let-facts.md will emit for a `let` whose fact
/// is used, which no source elaborates to yet.
fn with_facts(
    session: &mut Session,
    plain: &str,
    key: &str,
    tailrec: bool,
) -> Result<DefId, String> {
    with_facts_calling(session, plain, key, tailrec, &[])
}

/// [`with_facts`], with the calls of each `(plain, copy)` of `copies` made
/// calls of the copy.
fn with_facts_calling(
    session: &mut Session,
    plain: &str,
    key: &str,
    tailrec: bool,
    copies: &[(DefId, DefId)],
) -> Result<DefId, String> {
    use std::rc::Rc;
    use stitchwort_core::ProofMark;
    use stitchwort_core::registry::Builtin;
    let unit = elaborate(session, "Unit");
    let old = session
        .elab
        .lookup_def(plain)
        .expect("the plain definition");
    let always_unit = session
        .elab
        .lookup_def("Std.Effect.alwaysUnit")
        .expect("`alwaysUnit`");
    let (ty, body, bind, bind_always, next_id) = {
        let g = session.elab.ev();
        let registry = g.env.registry();
        let def = g.def(old);
        (
            def.ty().clone(),
            (**def.body().expect("a body")).clone(),
            registry.def(Builtin::Bind).unwrap(),
            registry.def(Builtin::BindAlways).unwrap(),
            DefId(g.env.defs().len()),
        )
    };
    let [bind_dv, bind_always_dv, lift_d, row_op, row_res] = [
        Builtin::BindDv,
        Builtin::BindAlwaysDv,
        Builtin::LiftD,
        Builtin::RowOp,
        Builtin::RowRes,
    ]
    .map(|b| session.elab.ev().env.registry().def(b).unwrap());
    let app = |head: Term, args: Vec<(Term, Icit)>| {
        (args.into_iter()).fold(head, |f, (a, icit)| Term::App(Rc::new(f), Rc::new(a), icit))
    };
    let g = session.elab.ev();
    let mut rewritten = false;
    let body = body
        .rewrite_up(&g, &mut |t| {
            if matches!(t, Term::Def(id) if *id == old) {
                return Ok(Some(Term::Def(next_id)));
            }
            if let Term::Def(id) = t
                && let Some((_, copy)) = copies.iter().find(|(plain, _)| plain == id)
            {
                rewritten = true;
                return Ok(Some(Term::Def(*copy)));
            }
            let (head, args) = spine(t);
            let (Term::Def(id), [op, res, a, b, comp, next]) = (head, args.as_slice()) else {
                return Ok(None);
            };
            let mut lam = next.0;
            while let Term::Loc(_, inner) | Term::Ann(inner, _) = lam {
                lam = inner;
            }
            let Term::Lam(x, icit, rest, mark) = lam else {
                return Ok(None);
            };
            let fact = Term::Lam(
                "fact".into(),
                Icit::Explicit,
                Rc::new(rest.shift(&g, 1, 0)?),
                ProofMark::Unknown,
            );
            let next = Term::Lam(x.clone(), *icit, Rc::new(fact), *mark);
            let property = Term::Lam(
                "x".into(),
                Icit::Explicit,
                Rc::new(unit.clone()),
                ProofMark::Unknown,
            );
            // `bindDv a b d row (liftD a d row c) next`, a total computation
            // in a row that may be partial: `bindAlwaysDv a b (x => Unit) d
            // row c (alwaysUnit c) (x fact => …)`.
            if *id == bind_dv {
                let (a, b, d, row) = (op.0.clone(), res.0.clone(), a.0.clone(), b.0.clone());
                let (lift, lifted) = spine(comp.0);
                let (Term::Def(lift), [_, _, _, c]) = (lift, lifted.as_slice()) else {
                    return Ok(None);
                };
                if *lift != lift_d {
                    return Ok(None);
                }
                let c = c.0.clone();
                let of_row = |f: DefId| app(Term::Def(f), vec![(row.clone(), Icit::Explicit)]);
                let holds = app(
                    Term::Def(always_unit),
                    vec![
                        (of_row(row_op), Icit::Implicit),
                        (of_row(row_res), Icit::Implicit),
                        (a.clone(), Icit::Implicit),
                        (c.clone(), Icit::Explicit),
                    ],
                );
                rewritten = true;
                return Ok(Some(app(
                    Term::Def(bind_always_dv),
                    vec![
                        (a, Icit::Implicit),
                        (b, Icit::Implicit),
                        (property, Icit::Implicit),
                        (d, Icit::Explicit),
                        (row, Icit::Explicit),
                        (c, Icit::Explicit),
                        (holds, Icit::Explicit),
                        (next, Icit::Explicit),
                    ],
                )));
            }
            if *id != bind {
                return Ok(None);
            }
            let (op, res, a, b, comp) = (
                op.0.clone(),
                res.0.clone(),
                a.0.clone(),
                b.0.clone(),
                comp.0.clone(),
            );
            let holds = app(
                Term::Def(always_unit),
                vec![
                    (op.clone(), Icit::Implicit),
                    (res.clone(), Icit::Implicit),
                    (a.clone(), Icit::Implicit),
                    (comp.clone(), Icit::Explicit),
                ],
            );
            rewritten = true;
            Ok(Some(app(
                Term::Def(bind_always),
                vec![
                    (op, Icit::Implicit),
                    (res, Icit::Implicit),
                    (a, Icit::Implicit),
                    (b, Icit::Implicit),
                    (property, Icit::Implicit),
                    (comp, Icit::Explicit),
                    (holds, Icit::Explicit),
                    (next, Icit::Explicit),
                ],
            )))
        })
        .unwrap();
    assert!(rewritten, "`{plain}` has no `bind` to rewrite");
    let id = session
        .elab
        .admit_term_for_test(key, &ty, &body, tailrec)
        .map_err(|d| format!("{}: {}", d.code, d.message))?;
    assert_eq!(id, next_id, "the copy's id was guessed wrong");
    Ok(id)
}

/// `Effect.bindAlways` is `Effect.bind` handing on a proof
/// (docs/proposals/effectful-let-facts.md, stage 1): run, counted, timed
/// and checked for `@[tailrec]` as `bind` is. Each definition here is a
/// copy of one the source elaborates with `bind`, rewritten to
/// `bindAlways`.
#[test]
fn a_bind_with_a_fact_runs_counts_and_costs_as_bind() {
    with_pilot(Some(FACT_SOURCE), |session| {
        with_facts(
            session,
            "CostAuditFact.addSmall",
            "CostAuditFact.addSmallFact",
            false,
        )
        .unwrap();
        // A tail call in the rest after a `bindAlways` is a tail call.
        with_facts(
            session,
            "CostAuditFact.walk",
            "CostAuditFact.walkFact",
            true,
        )
        .unwrap();
        // A recursive call in the computation isn't.
        let late = with_facts(
            session,
            "CostAuditFact.walkLate",
            "CostAuditFact.walkLateFact",
            true,
        );
        assert!(
            late.as_ref().is_err_and(|e| e.starts_with("E-TAILREC")),
            "{late:?}"
        );
        let pairs = [
            Pair {
                f: "CostAuditFact.addSmallFact",
                time: "CostAuditFact.addSmallFact.time",
                args: |n| vec![n.to_string()],
                audited: true,
            },
            Pair {
                f: "CostAuditFact.walkFact",
                time: "CostAuditFact.walkFact.time",
                args: |n| vec![numbers(n)],
                audited: true,
            },
        ];
        let mismatches = audit(session, &pairs);
        assert!(mismatches.is_empty(), "{mismatches:#?}");
        for (plain, fact) in [("addSmall", "addSmallFact"), ("walk", "walkFact")] {
            ensure_time(session, &format!("CostAuditFact.{plain}.time"));
            for n in SIZES {
                let arg = if plain == "walk" {
                    numbers(n)
                } else {
                    n.to_string()
                };
                // Same result, same calls but for the sequencing (free
                // either way), same time.
                let ran = |session: &mut Session, f: &str| {
                    let term = elaborate(
                        session,
                        &format!("Std.Fail.toOption (() => CostAuditFact.{f} {arg})"),
                    );
                    let g = &session.elab.ev();
                    let _sealed = unsealed(g);
                    format!("{:?}", reference::eval(g, &[], &term).unwrap())
                };
                assert_eq!(ran(session, plain), ran(session, fact), "{fact} {arg}");
                let (counted_plain, breakdown) =
                    count(session, &format!("CostAuditFact.{plain} {arg}"));
                let (counted, fact_breakdown) =
                    count(session, &format!("CostAuditFact.{fact} {arg}"));
                assert_eq!(
                    counted_plain, counted,
                    "{breakdown} against {fact_breakdown}"
                );
                assert!(!fact_breakdown.contains("bindAlways"), "{fact_breakdown}");
                assert_eq!(
                    time(session, &format!("CostAuditFact.{plain}.time {arg}")),
                    time(session, &format!("CostAuditFact.{fact}.time {arg}")),
                    "{fact} {arg}"
                );
            }
        }
    });
}

/// What `name`, a `main`, prints on each backend that runs programs here:
/// the reference evaluator, the fast runtime's machine, and JavaScript
/// under Node. (Native code compiles the machine's lowered program, so it
/// sees what the machine does; its tests are in `stitchwort-cli`.)
fn printed_by_each_backend(session: &mut Session, name: &str) -> Vec<(&'static str, String)> {
    let main = session.main_named(name, "cost-pilot").unwrap();
    let mut out = Vec::new();
    let mut printed = Vec::new();
    session
        .run_main(&main, &mut &b""[..], &mut printed)
        .unwrap_or_else(|e| panic!("{name} on the reference evaluator: {e}"));
    out.push(("reference", String::from_utf8(printed).unwrap()));
    let mut printed = Vec::new();
    session
        .run_main_fast(&main, &mut &b""[..], &mut printed)
        .unwrap_or_else(|e| panic!("{name} on the machine: {e}"));
    out.push(("machine", String::from_utf8(printed).unwrap()));
    let program = session
        .extract_program(&main)
        .unwrap_or_else(|d| panic!("{name} as JavaScript: {}", d.message));
    let dir = crate::temp_folder::TempFolder::new(&format!("stitchwort-bind-always-{name}"));
    std::fs::write(dir.join("program.mjs"), &program.module).unwrap();
    std::fs::write(dir.join("run.mjs"), &program.launcher).unwrap();
    let ran = std::process::Command::new("node")
        .arg(dir.join("run.mjs"))
        .arg(dir.join("error.txt"))
        .stdin(std::process::Stdio::null())
        .output()
        .expect("run node (in the nix dev shell)");
    let error = std::fs::read_to_string(dir.join("error.txt")).unwrap_or_default();
    assert!(
        ran.status.success(),
        "{name} under Node: {:?} {error} {}",
        ran.status,
        String::from_utf8_lossy(&ran.stderr)
    );
    out.push(("js", String::from_utf8(ran.stdout).unwrap()));
    out
}

/// A program whose `bind`s are made `bindAlways` prints what the original
/// prints on every backend: the runtimes run it as `bind`, with the fact
/// erased (SW-6929). Likewise in a row that may be partial (`addTo`'s
/// `{Fail | e}`, total in `main` and partial in `mainPartial`), where a total
/// computation's `bindDv (liftD c)` is made `bindAlwaysDv c` (SW-6935).
/// (`twice`'s computations are its callback's, which may be partial, so no
/// fact can be stated of them and it is left as it is.)
#[test]
fn a_bind_with_a_fact_runs_as_bind_on_every_backend() {
    with_pilot(Some(FACT_SOURCE), |session| {
        let mut copies = Vec::new();
        for (plain, tailrec) in [("addSmall", false), ("walk", true), ("addTo", false)] {
            let plain = format!("CostAuditFact.{plain}");
            let old = session.elab.lookup_def(&plain).unwrap();
            let copy = with_facts(session, &plain, &format!("{plain}Fact"), tailrec).unwrap();
            copies.push((old, copy));
        }
        for main in ["main", "mainPartial"] {
            with_facts_calling(
                session,
                &format!("CostAuditFact.{main}"),
                &format!("CostAuditFact.{main}Fact"),
                false,
                &copies,
            )
            .unwrap();
        }
        for (main, expected) in [
            (
                "main",
                "[Some 2, None, Some 0, None, Some 4, None, Some 10, Some 3, None]\n",
            ),
            ("mainPartial", "[6, 2]\n"),
        ] {
            for name in [main.to_string(), format!("{main}Fact")] {
                let name = format!("CostAuditFact.{name}");
                for (backend, printed) in printed_by_each_backend(session, &name) {
                    assert_eq!(printed, expected, "{name} on {backend}");
                }
            }
        }
        // As fast as `bind`: the library's twins with a fact are neither
        // called nor generated, and the copies lower to their originals'
        // code. In `main`, `addTo` runs only at the empty row, as its variant
        // `addTo[empty]`, so through the specialiser; in `mainPartial` at a
        // partial row, through the backends' own rewrite. The optimiser
        // inlines a small function into its callers, and its code is then
        // theirs: so `main` is compared too, and a function is in both
        // programs or in neither. `walk` is recursive, which stays a call:
        // one comparison is always of a function by itself.
        for (main, functions, stays) in [
            (
                "main",
                &["main", "addSmall", "walk", "addTo"][..],
                Some("walk"),
            ),
            ("mainPartial", &["mainPartial", "addTo"][..], None),
        ] {
            let [plain_main, fact_main] = [main.to_string(), format!("{main}Fact")].map(|m| {
                session
                    .main_named(&format!("CostAuditFact.{m}"), "cost-pilot")
                    .unwrap()
            });
            let program = session.lower_fast(&fact_main).unwrap().to_string();
            let js = session.extract_program(&fact_main).unwrap().module;
            for (backend, code) in [("machine", &program), ("js", &js)] {
                assert!(!code.contains("bindAlways"), "{main} on {backend}: {code}");
            }
            // `None` for a function the program doesn't have: every call of
            // it was inlined.
            let lowered = |main, f: &str| {
                let program = session.lower_fast(main).unwrap();
                let code = program.display_named(&format!("CostAuditFact.{f}*"));
                if code.is_empty() {
                    return None;
                }
                // Lambdas are numbered across the program, and so are the
                // constants lifted out of a function (`addTo.%57`).
                let mut out = String::new();
                let mut chars = code.chars().peekable();
                while let Some(c) = chars.next() {
                    out.push(c);
                    if c == 'λ' || c == '%' {
                        while chars.peek().is_some_and(char::is_ascii_digit) {
                            chars.next();
                        }
                    }
                }
                Some(out.replace("Fact", ""))
            };
            for f in functions {
                let plain = lowered(&plain_main, f);
                assert_eq!(
                    plain,
                    lowered(&fact_main, &format!("{f}Fact")),
                    "{f} in {main}"
                );
                assert!(
                    plain.is_some() || (*f != main && stays != Some(*f)),
                    "{f} isn't in {main}'s program"
                );
            }
        }
    });
}

/// Time bounds that leave out an array copy the program makes are refused,
/// and the bounds with it hold (SW-8590). In each, the change is in a function
/// whose own time counts it as made in place, and the call had no verdict:
/// a ring of functions longer than the search for an unread parameter went, a
/// named function given some of its arguments, a definition without a
/// parameter for the array, an instance's method, and a lambda applied where
/// it is written. Three read an array out of another, whose items were taken
/// as unshared because it is. In one, a callback changes its second
/// parameter, and the variable beside the array was read for the array. Then
/// a `let` that a change made is changed in a lifted `match`, whose kernel
/// body makes the `let` again and whose run body is given the caller's. In
/// the last four, a `match` reads an array's list out. The bounds without a
/// copy hold where the machine makes none: the array isn't used again, a row
/// is read once out of an array of arrays made here, or the list isn't read.
#[test]
fn a_time_bound_without_its_copy_is_refused() {
    let mut ring = String::from("type Held = { cells: Array Nat, n: Nat }\n\n");
    for i in 0..9 {
        ring.push_str(&format!(
            "def h{i} (cells: Array Nat) (same: Held) (k: Nat): Held :=\n  match k with\n    \
             | 0 => {{ cells = cells.set 0 1, n = 0 }}\n    | Succ j => h{} cells same j\n\n",
            (i + 1) % 9
        ));
    }
    ring.push_str(
        "def shared (a: Array Nat): Nat :=\n  let start: Held := { cells = a, n = 0 }\n  \
         let { cells, n } := start\n  let same: Held := { cells, n }\n  \
         (h0 cells same n).cells.size\n",
    );
    let set = "def setAt (i: Nat) (a: Array Nat): Array Nat := a.set i 1\n\n";
    let programs = [
        ring,
        format!(
            "{set}def call (f: a → b) (x: a): b := f x\n\n\
             def shared (a: Array Nat): Nat := (call (setAt 0) a).size + a.size\n"
        ),
        format!(
            "{set}def reduced: Array Nat → Array Nat := setAt 0\n\n\
             def shared (a: Array Nat): Nat := (reduced a).size + a.size\n"
        ),
        "def first (a: Array t): Array t := match a.get 0 with\n  | None => a\n  \
         | Some x => a.set 0 x\n\n\
         interface Marks (t: Type) = { mark: t → t }\n\n\
         instance Marks.array: Marks (Array t) := { mark = first }\n\n\
         def shared (a: Array Nat): Nat := (Marks.mark a).size + a.size\n"
            .to_string(),
        format!(
            "{set}type Box = {{ arr: Array Nat, tag: Nat }}\n\n\
             interface Bump (t: Type) = {{ bump: t → t }}\n\n\
             instance bumpBox: Bump Box := {{ bump = b => {{ b | arr = setAt 0 b.arr }} }}\n\n\
             def shared (a: Array Nat): Nat :=\n  \
             (Bump.bump ({{ arr = a, tag = 1 }}: Box)).tag + a.size\n"
        ),
        format!(
            "{set}def shared (a: Array Nat): Nat :=\n  (a |> (m => setAt 0 m)).size + a.size\n"
        ),
        format!(
            "{set}def shared (a: Array Nat): Nat :=\n  (((_: Nat) => setAt 0 a) 3).size + a.size\n"
        ),
        format!(
            "{set}def shared (a: Array Nat): Nat :=\n  ((a, 1) |> (match | (x, y) => (setAt y x).size)) + a.size\n"
        ),
        format!(
            "{set}def shared (a: Array Nat): Nat :=\n  (([a].toArray.getOr 0 (Array.replicate 1 0)).set 0 1).size + a.size\n"
        ),
        format!(
            "{set}def shared (a: Array Nat): Nat :=\n  match (Array.replicate 1 a).get 0 with\n    | None => 0\n    \
             | Some x => (x.set 0 1).size + a.size\n"
        ),
        format!(
            "{set}def shared (a: Array Nat): Nat :=\n  match [a].toArray.pop with\n    | None => 0\n    \
             | Some (_, x) => (x.set 0 1).size + a.size\n"
        ),
        "def over (a: Array Nat) (l: List Nat): Nat :=\n  \
         (l.foldRight a (x y => y.set x 1)).size + a.size\n\n\
         def shared (a: Array Nat): Nat := over a [1, 2]\n"
            .to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  let r := match o with\n    | Some k => (b.push k).size\n    | None => 0\n  r + b.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  (match o with\n    | Some k => (b.push k).size\n    | None => 0) + b.size\n".to_string(),
        "def pushSize (b: Array Nat) (k: Nat): Nat := (b.push k).size\n\ndef shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  let r := match o with\n    | Some k => pushSize b k\n    | None => 0\n  r + b.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  let r := match o with\n    | Some k => (b.push k).size\n    | None => 0\n  r + (b.push 9).size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.push 1\n  let r := match o with\n    | Some k => (b.set 0 k).size\n    | None => 0\n  r + (b.push 9).size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  let c := b.push 1\n  let r := match o with\n    | Some k => (c.push k).size\n    | None => 0\n  r + c.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := if a.size == 3 then a.set 0 5 else a.push 1\n  let r := match o with\n    | Some k => (b.push k).size\n    | None => 0\n  r + b.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  let r := match o with\n    | Some k => b.push k\n    | None => b\n  r.size + b.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  [1, 2, 3].foldLeft 0 (acc x => acc + (match o with\n    | Some _ => (b.push x).size\n    | None => 0))\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  [1, 2, 3, 4, 5].foldLeft 0 (acc x => acc + ((match o with\n    | Some _ => b\n    | None => Array.replicate 1 0).push x).size)\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let b := a.set 0 5\n  def go (k: Nat): Nat := (b.push k).size\n  go 1 + b.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  match a with\n    | { toList } => toList.headOr 0\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  match a with\n    | { toList = [x, ..rest] } => x\n    | { toList = [] } => 0\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  match Some a with\n    | Some { toList = [x, ..rest] } => x\n    | _ => 0\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let { toList } := a\n  toList.headOr 0\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let e := (a.push 1, 1)\n  let r := match o with\n    | Some k => e.fst.set 1 3\n    | None => e.fst\n  r.size + e.fst.size\n".to_string(),
        "type BoxedArray = { arr: Array Nat, tag: Nat }\n\ndef shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let e := ({ arr = a.push 1, tag = 1 }: BoxedArray)\n  let r := match o with\n    | Some k => (e.arr.swap 0 1).size\n    | None => 0\n  r + e.arr.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let e := a.set 1 3\n  let r := match o with\n    | Some k => e.swap 0 1\n    | None => e\n  r.size + e.size\n".to_string(),
        "type BoxedArray = { arr: Array Nat, tag: Nat }\n\ndef shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let e := a.push 2\n  let r := match ({ arr = Array.replicate 1 0, tag = 1 }: BoxedArray) with\n    | { arr, tag } => (e.swap 0 tag).size\n  r + e.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let e := a.set 1 3\n  let r := match o with\n    | Some k => (e.push 1).size\n    | None => 0\n  r + e.size\n".to_string(),
        "def shared (a: Array Nat): Nat :=\n  let o := a.get 1\n  let u := 3\n  let e := (a.push 1, 1)\n  let r := match o with\n    | Some k => e.fst.set 1 3\n    | None => e.fst\n  r.size + e.fst.size\n".to_string(),
    ];
    let names = [
        "def only (n: Nat): Nat := (reduced (Array.replicate (count := n) 0)).size",
        "def again: Array Nat → Array Nat := reduced\n\n\
         def only (n: Nat): Nat := (again (Array.replicate (count := n) 0)).size",
        "def the (i: Nat): Array Nat → Array Nat := setAt i\n\n\
         def only (n: Nat): Nat := (the 0 (Array.replicate (count := n) 0)).size",
        "def only (n: Nat): Nat := (Array.replicate (count := n) 0 |> (m => setAt 0 m)).size",
        "def only (n: Nat): Nat :=\n  let rows := [Array.replicate (count := n) 0].toArray\n  \
         ((rows.getOr 0 (Array.replicate 1 0)).set 0 1).size",
        "def kept (a: Array Nat) (o: Option Nat): Nat :=\n  let b := a.set 0 5\n  match o with\n    | Some k => (b.push k).size\n    | None => 0\n\ndef only (n: Nat): Nat := kept (Array.replicate (count := n) 0) (Some 1)",
        "def kept (a: Array Nat) (o: Option Nat): Nat :=\n  let b := a.push 1\n  let c := match o with\n    | Some k => b.push k\n    | None => b\n  (c.push 2).size\n\ndef only (n: Nat): Nat := kept (Array.replicate (count := n) 0) (Some 1)",
        "def unread (a: Array Nat): Nat := match a with\n  | { toList = _ } => a.size\n\ndef only (n: Nat): Nat := unread (Array.replicate (count := n) 0)",
    ];
    let time = "shared.time (Array.replicate (count := 3000) 0)";
    let errors = |program: &str, bound: String| {
        let source = format!(
            "import Std (Array, Nat, Option)\n\n{program}\n\
                 theorem bound: {bound} := byComputing\n"
        );
        stitchwort_driver::driver::with_stack(STACK, move || {
            let mut session = Session::for_stack(STACK);
            session.use_test_std_cache();
            (session
                .load("bound.sw", &source)
                .err()
                .into_iter()
                .flatten())
            .filter(|d| d.severity == stitchwort_syntax::Severity::Error)
            .map(|d| d.code.to_string())
            .collect::<Vec<_>>()
        })
    };
    for program in programs {
        assert_eq!(
            errors(&program, format!("{time} ≤ 3000")),
            ["E-REFL"],
            "{program}"
        );
        assert_eq!(
            errors(&program, format!("3000 < {time}")),
            Vec::<String>::new(),
            "{program}"
        );
    }
    for name in names {
        let program = format!("{set}def reduced: Array Nat → Array Nat := setAt 0\n\n{name}\n");
        assert_eq!(
            errors(&program, "only.time 3000 ≤ 3020".to_string()),
            Vec::<String>::new(),
            "{program}"
        );
    }
}

/// Taking a value of each built-in type apart in a `match` costs what the
/// runtimes do for it (SW-8590): nothing for a number, a character or a
/// text, and for an array the list the branch reads, its length plus 1, as
/// `a.toList` costs. The machine's count of array copies doesn't see that
/// list, so only this guards it. A `Bytes` taken apart has no time.
#[test]
fn a_match_on_a_built_in_type_costs_what_the_runtimes_do() {
    let codes = |source: &'static str| {
        stitchwort_driver::driver::with_stack(STACK, move || {
            let mut session = Session::for_stack(STACK);
            session.use_test_std_cache();
            (session.load("match.sw", source).err().into_iter().flatten())
                .filter(|d| d.severity == stitchwort_syntax::Severity::Error)
                .map(|d| d.code.to_string())
                .collect::<Vec<_>>()
        })
    };
    assert_eq!(
        codes(
            r#"
import Std (Array, List, Nat, Option, Int, Char, Float, Fin, Text, Vec)

def nat (n: Nat): Nat := match n with
  | Zero => 0
  | Succ k => k

def natLiteral (n: Nat): Nat := match n with
  | 3000 => 1
  | _ => 0

def int (i: Int): Nat := match i with
  | OfNat n => n
  | NegSucc n => n

def char (c: Char): Nat := match c with
  | MkChar code _ => code

def float (x: Float): Nat := match x with
  | { bits, valid } => bits

def fin (i: Fin 3): Nat := match i with
  | FZero => 0
  | FSucc _ => 1

def array (a: Array Nat): Nat := match a with
  | { toList } => 0

def arrayList (a: Array Nat): Nat := match a with
  | { toList = [x, ..rest] } => x
  | { toList = [] } => 0

def arrayListTwice (a b: Array Nat): Nat := match a, b with
  | { toList = [x, ..rest] }, { toList = [y, ..more] } => x + y
  | _, _ => 0

def inVec (rows: Vec (Array Nat) 1): Nat := match rows with
  | VCons ({ toList = [x, ..rest] }) _ => x
  | VCons ({ toList = [] }) _ => 0

def text (t: Text): Nat := match t with
  | MkText [c, ..rest] => c.toNat
  | MkText [] => 0

def textUnused (t: Text): Nat := match t with
  | MkText _ => 0

def textTwice (t u: Text): Nat := match t, u with
  | MkText [c, ..rest], MkText [d, ..more] => c.toNat + d.toNat
  | _, _ => 0

def textBuilt (cs: List Char): Text := MkText cs

def textWritten (n: Nat): Text := MkText ['a', 'b', 'c']

theorem natIs: nat.time 3000 = 1 := byComputing
theorem natLiteralIs: natLiteral.time 3000 = 1 := byComputing
theorem intIs: int.time -3000 = 1 := byComputing
theorem charIs: char.time 'a' = 1 := byComputing
theorem floatIs: float.time 1.5 = 1 := byComputing
theorem finIs: fin.time FZero = 1 := byComputing
theorem arrayIs: array.time (Array.replicate 30 0) = 1 := byComputing
theorem arrayListIs: arrayList.time (Array.replicate 30 0) = 32 := byComputing
theorem arrayListTwiceIs: arrayListTwice.time (Array.replicate 30 0) (Array.replicate 50 0) = 84 := byComputing
theorem inVecIs: inVec.time (VCons (Array.replicate 30 0) VNil) = 32 := byComputing
theorem textIs: text.time "abc" = 6 := byComputing
theorem textUnusedIs: textUnused.time "abc" = 1 := byComputing
theorem textTwiceIs: textTwice.time "abc" "defgh" = 14 := byComputing
theorem textBuiltIs: textBuilt.time ['a', 'b', 'c'] = 5 := byComputing
theorem textWrittenIs: textWritten.time 0 = 1 := byComputing
theorem textToListIs: Text.toList.time "abc" = 5 := byComputing
theorem textFromListIs: Text.fromList.time ['a', 'b', 'c'] = 5 := byComputing
theorem textIsEmptyIs: Text.isEmpty.time "abc" = 1 := byComputing
theorem textUnconsIs: Text.uncons.time "abc" = 1 := byComputing
"#
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        codes(
            r#"
import Std (Bytes, List)

def bytes (b: Bytes): Nat := match b with
  | { toList } => toList.length

def cost (b: Bytes): Nat := bytes.time b
"#
        ),
        ["E-NO-TIME"]
    );
}
