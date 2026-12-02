# SW-5532 review: `abstract type`, stage 1

Opus review, 2 December 2026, of `lane/SW-5532` at `d97967964` against
docs/proposals/abstract-types.md §5, §6a (D3868) and §7. Probes were run with the lane's
release binary in a copy of `examples/projects/accept/abstract-type` (`Counts`, `Voting`),
one namespace a probe.

**Verdict: one blocking finding (F1, a full way round D3868), one medium (F2), the rest
small.** The hiding itself (names, patterns, `cases`, updates, `unfolding`, `f.unfold`)
held against every probe tried.

## F1 (high): rule 3 proves facts about every value, through a function inside the data

`plain_data` (`crates/elab/src/abstract_types.rs:518`) looks only for a `Pi` written
directly as a constructor's field (`:529`) or passed as a type argument. It doesn't look
inside a field's type, or through a synonym. So an equation whose type is "data" by this
test can still hold lambdas, and `conv` in `closed_sealed_refl` (`:555`) compares them
under their binders with the sealed functions unfolded: a fact about a variable,
written as a closed term. This probe checks, with no axioms (`stitchwort axioms`):

```
namespace P1
import Counts (Tally)
import Std (List, Nat, Eq)

type Fns = { fs: List (Tally -> Nat) }

theorem leak: ({ fs = [t => (t.vote True).yeses] }: Fns) = { fs = [t => t.yeses + 1] } := byComputing

def Fns.first (x: Fns) (t: Tally): Nat := match x.fs with
  | [h, .._] => h t
  | [] => 0

theorem everyTally ∀ (t: Tally): (t.vote True).yeses = t.yeses + 1 :=
  Eq.cong (x => Fns.first x t) leak
```

`everyTally` is exactly what `byComputing` refuses on its own (probe P4: E-REFL with the
new notes). Two more ways in, by the same route:

- a synonym: `type Fn = Tally -> Nat`, `type Box = { f: Fn }`, then
  `({ f = t => (t.vote True).yeses }: Box) = { f = t => t.yeses + 1 } := byComputing`
  checks (P3);
- a stuck head at type `Nat`: with `opaque def hold (f: Tally -> Nat): Nat := 0` outside
  the home, `hold (t => (t.vote True).yeses) = hold (t => t.yeses + 1) := byComputing`
  checks (P2). Not useful by itself, but the same comparison under a binder.

This breaks D3868's intent (a proof about a variable depends on the representation),
not only the hiding of names. It is not a soundness bug: the kernel checks the lifted
theorem under today's rules.

**Fix:** what §6a already says: state rule 3 by the computed value. With the sealed set
transparent, evaluate each side to full normal form and accept only if both are
first-order data: constructors and literals all the way down, with no lambda, no `Pi`
and no stuck application, and equal. That closes all three probes whatever the
equation's type. A deeper `plain_data` (into field types, through synonyms) can stay as
a cheap early exit, but on its own it is the wrong guard (P2 has type `Nat`). Each probe
above becomes a reject example.

## F2 (medium): sealed recursive functions lose `unfold`, `eqN` and `induct` in the home

Rule 1 says that inside the home "proofs unfold on variables as today". A function
written with clauses in the home gets no generated equations at all:

```
namespace Tr
import Std (Nat)

abstract type Tree = | Leaf | Node (left: Tree) (right: Tree)

def Tree.size: Tree -> Nat
  | Leaf => 1
  | Node l r => l.size + r.size

theorem sizeNode ∀ (l r: Tree): (Node l r).size = l.size + r.size := Tree.size.eq2 l r
```

gives `E-NO-EQUATION: Tr.Tree.size.eq2 isn't generated`; `Tree.size.induct` the same,
and `Tree.size.unfold` gives `E-NO-UNFOLD-EQUATION`. Without `abstract`, the file
checks; with `opaque def Tree.size` (no abstract type) `eq2` and `unfold` exist. So the
sealing path marks the definition opaque by a route equation generation doesn't follow
[inferred, not traced: `mark_opaque_signature` in `opaque.rs` sets the kernel flag for a
sealed def while the signature still says `opaque: false`]. Std's Bag, Set and Map name none of these today
[measured: no `.eqN`, `.induct` or `.unfold` in `std/Bag`, `std/Set`, `std/Map`], so
stage 2 isn't blocked; AoC and roguelike types (stage 5) would be. Fix: generate them
as for `opaque def`; rule 2 already keeps them home-only. Test: `Tr` above as an accept
example.

## F3 (low): `byDecision` on a closed goal isn't covered

`theorem t: (count [True]).yeses = 1 := byDecision` outside the home is `E-AUTO-STUCK`,
with the note that the functions "compute only on values with no variables in them",
though the goal has none. §6a ("Tests, examples and instances") expected `decide` to take
rule 3's route. Rule 3 is wired only into `rfl_against_equation` (`check.rs:8116`).
Either route closed decisions through it too, or file it; the note is misleading either
way.

## F4 (low): a home declaration's `unfolding` list is every earlier sealed function

`sealed_before` (`abstract_types.rs:172`) lists every final sealed definition of the
home in the environment, not those the declaration reaches. The list is hashed
(`core/src/hash.rs:802`), so every home declaration's hash depends on every function
before it: editing one body re-hashes, and re-checks, everything after it in the home. If
a check's environment can hold a sibling sub-namespace of the home that the unit doesn't
import, the list, and the hash, would depend on what was loaded [inferred, not
measured]. Suggested: elaborate with the full list, then admit with the list trimmed
to the sealed functions the body and type reach (`sealed_reach`, as rule 3 does).
Rule 3's own list (`sealed_reach`) is fine: complete through definitions' bodies,
theorems skipped as the kernel never unfolds them, and hashed in sorted order. It may
include sealed functions reached only through a caller's own opaque function, which the
kernel never opens; harmless.

## F5 (low): messages

- Every note names all the home's abstract types, not the stuck function's:
  "functions of the abstract type `Shape` or `Tally`", "`Counts` declares the abstract
  type `Shape` and `Tally`" (singular "type"), "stated with `Shape` and `Tally`'s
  functions only" (`home_types`, `:284`, used at `:202`, `:261`). Name the function's
  own type; say "types" for more than one.
- `stitchwort doc Tr.Tree` from outside lists the constructors as `Members` (minor; the
  doc shows a representation no caller can use).

The E-ABSTRACT messages themselves are clear and list the right functions (`Tally.empty`,
`noes`, `total`, `vote`, `yeses`; fields left out).

## Departures the lane reported

- `T.ext` is still generated and usable outside; applying it leaves goals with fields
  (`a.yes = b.yes`) the caller can't write. A name leak, not a computing one. Treating
  `T.ext` like `f.unfold` (home-only) is the natural fix.
- `f.induct` refused outside: right, it states the body's case split.
- Instances in the home are not sealed (`mark_opaque_signature` skips them), so one
  written with fields computes on variables outside. The proposal accepts this (§6a,
  "Instances can't be sealed") and leaves it to the leak report; nothing warns today.

## Checked and clean

- **Hiding (item 1).** Refused outside the home, each with E-ABSTRACT: a record pattern
  through a synonym (`type T2 = Tally`), `.yes` as a section (`ts.map .yes`), `t |> .no`,
  `matches | Leaf => …`, a shared field of a data type (`t.left`: E-UNKNOWN-FIELD), a
  dotted definition into the type's namespace (`def Tally.peek … := t.yes`), and
  `Counts.Tally.peek2` (E-FOREIGN-NAMESPACE). `rewrite Tally.yeses.unfold` and
  `unfolding Tally.vote` are E-ABSTRACT with the lemma list. `cases h` on `h: a = b`
  doesn't split (E-CASES). A `let` value, an expression `let`, and a goal closed by
  `rewrite h` are rule-3 values, as §6a wants. `Tree.induct` / `Tree.rec` don't exist.
  Unification, `arithmetic` and the other tactics go through the kernel's evaluator,
  where sealed functions are opaque, so only rule 3 opens them (F1).
  `byWalking [unfold f]` was read, not probed: its unfolding goes through the same
  evaluator.
- **Rule 3, closedness (item 2).** Metas, free variables and free `Case`/`NumCase`
  indices are refused after zonking; lets are inlined by the quote. Plain data is the
  hole (F1). The helper is opaque with its owner's list plus the reach, so the kernel
  unfolds at least what the elaborator did.
- **Narrowing (item 3).** Every new path is gated on `abstract_homes` being non-empty or
  on an abstract `DataId` (`seals`, `sealed_before`, `sealed_equation`, `abstract_field`,
  `closed_sealed_refl`, the pattern and scope checks), and `abstract` parses only as a
  declaration's first word before `type`. Std is untouched (`git diff --stat`). A
  program without `abstract` sees no change; one with it may lose proofs inside the home
  (F2), which D3688 doesn't cover, since the program opted in.
- **Cache (item 4).** `FORMAT` 50 → 51 is right: `Tables` gains an encoded field. Making
  `Shape` abstract changes `Voting`'s cache key (`stitchwort dev keys`: `9c756b…` with,
  `c65bcc…` without), so dependents re-check; the sealed definitions' hashes change too.
- **Formatters (item 6).** The Rust formatter keeps `abstract` with a golden test. The
  self-hosted formatter's slice 1 grammar (`tools/fmt/src/Fmt/Grammar1.sw`) is `def`
  declarations only and `type` is outside its token alphabet, so `abstract type` is
  refused as every type declaration already is. No new narrowing.
