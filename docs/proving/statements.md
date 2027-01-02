# Writing statements

Part of the [proving guide](../proving-guide.md): how a theorem's statement is written.

Statements are read by people deciding what was proved, so write them as
statements. Use the operators, not the prefix forms: `a ∧ b`, `a ∨ b`,
`¬p`, `a ↔ b`, `x ≠ y`, `∀ (x: T) => p`, `∃ (x: T) => p`, rather than
`And a b`, `Or a b`, `Not p`, `Iff a b`, `Not (x = y)` or `Exists (x => p)`.
They are the same terms (same hashes), so proofs that take them apart with
`Inl`, `Both` and so on don't change.

A `Bool` where a proposition is expected means `b = True`
(docs/syntax.md, "A `Bool` as a proposition"), so state a test's fact
bare: `(h: xs.any p)`, `isSmall m ∧ isSmall n`, `¬a`. State facts with
`∧`; write `(a && b) = True` only for a fact a program hands you and you
mean to `rewrite` with, since that is the term an `if a && b` or a
`match h: a && b` gives (D3486). Keep `= True` on a side of `=`, and write
`b = False` as it is. A `False` in a statement is the `Bool`, so a goal
`False` is really `False = True`, which has no proof; for a proposition
with no proof, write `Void`.

Tests and statements (docs/guide/10-proofs.md, "Tests and
propositions"): take a fact about a test apart with the patterns of the
statement it reads as (`| Both a b`, `| Inl a`, `| { low, high }` for a
record reading), take a part with `h.left`, and write `.read` where the
whole fact is wanted as its statement (`h.read`, `(h.read x m).right`).
Build a fact with the statement's constructors (`Both a b`, `Inr hb`, a
record literal). Don't write a helper that converts a test to its
statement, or a `= True ↔` lemma, where a pattern or `.read` does it; `auto`
and `cases` already use the test facts in scope as what they read as, and
apply a `∀` once. A fact about `x ∉ xs` used as a `Bool` (the right side of
`&&`, say) reads in two layers, `not` and then the list's decision, and `.read`
keeps reading while the result is a test fact, so one `.read` gives `x ∉ xs`
(not `Decidable.notSound (List.decMem x xs)`); a proof of `x ∉ xs` stands for
the fact as it is (`examples/accept/readings-list-not-member.sw`). Where a type is
expected it stops at the first layer that has it; where none is (a `rewrite`
rule, a `let`'s value) or it still has an unknown (an argument of a lemma with
an `[auto …]` dictionary) it gives the first layer alone (`examples/accept/readings-argument-layer.sw`). A new test with a statement of its own gets a
`@[reading]` theorem beside it.

Build, open and project `∃` and `∧` proofs with tuples (D3631,
docs/syntax.md, "Proof tuples"): `(7, big, square)` proves `∃ (n: Nat) =>
n > 2 ∧ n * n = 49`, one part per binder and per conjunct, and is the same
term as `Witness 7 (Both big square)`. Open a hypothesis or a lemma's result
with a pattern `let`, `let (n, _, square) := lemma xs`, rather than a
one-arm `match`: on an `∃` it is that `match`, and it refines the goal; on
a proof of `∧` or a record of proofs it is projections, which don't read
the goal and hypotheses back (much quicker in a goal about a large term,
SW-4629), and the `match` only where the rest needs the goal refined.
Use the same tuple in `match` arms, lambda parameters, clause lambdas and
arms; `_` skips a part, and a last part names the rest of the chain
(`(x, a, rest)` gives `rest: B ∧ C`). For one part of a `∧`, write
`h.left` or `h.right`; deeper than that, a pattern `let` with `_`s reads
better than `h.right.right.left`. Write `Witness` and `Both` only where a
function is wanted (`hs.map (Witness x)`). An `∃` tuple needs its goal
known, so give a `let` the type if nothing else does. Records stay records:
a proposition with named parts is opened with `{ seen, .. }`.

**How many facts a statement concludes** (D3782). Up to three facts that
belong together go in one statement, joined with `∧`: `k < n ∧ p (s.at k) ∧
∀ (j: Nat) => j < k → p (s.at j) = False`. A fact that stands on its own,
that a caller would want without the others, is a theorem of its own. Past
three facts that callers take separately, conclude a proposition record
instead, with a name for each fact (`Stream.FoundRepeat` in
`crates/elab/src/std/Stream/Stream.sw`):

```stitchwort
type Stream.FoundRepeat (a: Type) (s: Stream a) (n: Nat) (r: Stream.Repeat a): Prop = {
  firstBefore: r.first < r.again,
  withinBound: r.again < n,
  …
}

theorem Stream.findRepeatSome ∀ [auto ord: Ord a] (s: Stream a) (n: Nat) (r: Stream.Repeat a):
    s.findRepeat n = Some r → Stream.FoundRepeat a s n r := …
```

A `type` header takes the element type explicitly (`(a: Type)`), and callers
write `Stream.FoundRepeat a s n r`. Callers write `(Stream.findRepeatSome s n
r found).withinBound`, or `let { withinBound, same, .. } := …`, never
`h.right.right.left`; build one with a record literal (`{ firstBefore,
withinBound, … }` once the facts have those names, or `{ h | withinBound =
… }` from another), or with `byFacts`. A field that is a lambda needs
brackets in a record literal: `noEarlierRepeat = (x y h1 h2 => …)`. `auto`,
`arithmetic`, `byFacts`, `cases` and `search` see each field as they see each
side of an `∧`. The same holds for a definition of a proposition: past three
parts that proofs open separately, make it a record (`Stream.SeenOk`,
`Doc.Proofs.SoundParts`). Each field is a proof whose statement doesn't
mention the other fields; name the fields after what they say
(`withinBound`), not their position, and give the record a doc comment and
each field a line where its name isn't enough. A conclusion `∃ (x: T) => …`
stays an `∃`, opened by a tuple that names its parts.

A theorem puts every variable before the colon, as a parameter
(`theorem plusZero ∀ (n: Nat): n + 0 = n`), and a proof by cases is a `match`
on them: `theorem timesOne ∀ (n: Nat): n * 1 = n := match n with | Zero => …
| Succ k => …` (D3470). The `∀` right after the name is how a theorem's header
reads as "for all"; it is cosmetic (the same term and hash), `stitchwort fmt`
writes it on every theorem with explicit parameters, and it stays off a header
with only implicit ones (D3472). Premises the proof names are parameters too
(`(h: x < y)`), not a `→` after the colon (D3471). This is the house style
for theorems; a `def` keeps its arms and its `→`. `stitchwort sweep
theorem-binders` converts old-style theorems; `check` warns (`L-THEOREM-BINDERS`) on a theorem whose statement still starts with `∀` after the colon, and the editor's quick fix "Move ∀ variables before the colon" converts it. Likewise `L-FORALL-ARROW` on a statement written `(x: T) → P` for `∀ (x: T) => P` (D3462), with the quick fix "Write ∀ instead of ->".

Write "for all" as `∀` in a quantified hypothesis and where a quantifier is
part of the statement itself, after the colon: `(all: ∀ (x: a) => x ∈ xs →
p x)`, `theorem t (p: Nat → Prop): (∀ (n: Nat) => p n) → p 0` (D3458). It is
the same term as `(x: T) → p`, so it's applied and introduced as before
(`all x mem`, `n => …`). A function type that isn't a proposition stays an
arrow, `(n: Nat) → Vec Nat n`. Goals print a quantified proposition with `∀` too, including one whose
result is a hypothesis's predicate applied to arguments (`∀ (x: a) => p x`,
with `p: a → Prop`). Messages, which have no types for the variables, show
that as `(x: a) → p x`. Write an ability row's result type
without parentheses: `{Fail} List Nat`, not `{Fail} (List Nat)` (D2307).
After a row whose first ability starts lowercase (`{e}`, `{e, f}`) or an
empty row `{}`, keep the brackets around a result that starts with a section,
a prefix operator, `match`, `if`, `include` or the like (`{e} (.f)`,
`{e} (-x) * y`): without them the row reads as a record joined to what
follows. An application or an atom needs none (`{e} f x`), and a row that
starts with an ability (`{IO | e}`, `{Fail, e}`) never reads as a record.
Build and match lists with brackets: `[x, ..xs]` and `[a, b, ..rest]`,
not `Cons x xs` (D2324); `Cons` stays only where it's used as a function
(`t => Cons t rs`, `fold Cons`). A rest before an append and an append
around a bracketed list are the same term to the checker: they compute to the
same list, so a motive may rely on either form.

```stitchwort
theorem same (x: Nat) (xs ys: List Nat):
    [x, ..xs ++ ys] = [x, ..xs] ++ ys := byComputing
```

Values that a lemma's own hypotheses or result determine go in square
brackets, as implicit parameters, so no caller writes `_` for them (D2422).
`Bool.andRight` is stated `[a: Bool] [b: Bool] (h: (a ∧ b) = True): b = True`
and called `Bool.andRight settled`, not `Bool.andRight _ _ settled`: the
checker reads `a` and `b` off the type of `settled`. Keep a parameter
explicit when callers have to supply it:

- it is not fixed by a later explicit argument or by the expected type
  (`List.distinctRange a b`, whose statement only mentions them);
- it is a function or predicate the hypothesis's type can't recover, such as
  the `p` of `List.memFilterElim xs p x` (higher-order unification guesses wrong
  and the error shows up far from the call);
- the lemma is passed as a function value (`List.all2Weaken rowWritten`),
  since implicit parameters are filled in where the name is used and the
  value then no longer has the function type expected.

When one call does need a value of an implicit parameter, name it:
`Bool.andLeft [a := Set.contains a key] [b := Set.contains b key]
(rewrite … in held)`.

A chain `a && b && c` nests to the right, `a && (b && c)`, so `Bool.andLeft`
gives `a = True` and `Bool.andRight` gives `(b && c) = True`, not `b = True`.
To reach `b`, take the right part first: `Bool.andLeft (Bool.andRight held)`,
and `c` is `Bool.andRight (Bool.andRight held)`.

Two kinds of lemma keep their parameters and binder kinds, because the
compiler applies them itself. Congruence lemmas (`FCong`, `FCongMem`,
`FCongRange`) have the parameters of `F`: `rewrite` and `decreasing` check
that shape and build explicit applications (`Option.mapCong` stays
`(x: Option a) → (f1: a → b) → (f2: a → b) → …`). And a lemma that
`crates/elab/src/omega/` or `Decidable.elimEq`'s users build calls to
changes only together with the code that builds them.

## A statement that spells out a match

A theorem statement that spells out a `match` is checked as any `match` is,
with the theorem's parameters, including its hypotheses, in scope, so a
hypothesis that rules out one of the arms makes that arm `W-UNREACHABLE`
("this case can't happen: here `selected` is `None = Some value`"). It still
checks, but the warning is right: the arm can never be reached, and std's
`the_library_has_no_unreachable_arms` test fails on it. Hold the match in a
small helper definition, where no hypothesis is in scope, and state the
theorem about the helper (as `Parse.oneValue` does for `Parse.runsOneStep` in
`crates/elab/src/std/Parse/Runs.sw`):

```
-- warns W-UNREACHABLE on `| None`: `selected` rules that arm out
theorem selectedIsValue ∀ (chosen: Option Nat) (value: Nat) (selected: chosen = Some value):
    (match chosen with
      | Some value => value
      | None => 0) = value :=
  rewrite selected then byComputing

-- no warning: the match is in a definition, out of `selected`'s scope
def oneValue (chosen: Option Nat): Nat :=
  match chosen with
    | Some value => value
    | None => 0

theorem selectedIsValueViaHelper ∀ (chosen: Option Nat) (value: Nat) (selected: chosen = Some value):
    oneValue chosen = value :=
  rewrite selected then byComputing
```

A statement that spells out a Prop-valued `match` (`match t with | A => x = 1
| B => True`) can also fail with `E-AUTO-NONE` when `auto` needs a proof of
it: the match is checked where it is written, and the same match written again
is a different helper, so hold it in a helper definition and state the
theorem, its hypotheses and the lemmas about the helper, as above.
