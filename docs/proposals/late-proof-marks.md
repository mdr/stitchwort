# Marks for variables typed late (SW-7732)

## The problem

A variable of the context carries its proof mark from the moment it is
bound: `Ctx::bind` reads the mark off the type as the type is then. An
unannotated lambda parameter is bound with an unknown for its type. When
the unknown is solved to a proposition, the variable in the environment,
and in every value built from it, still says "unknown", so the unifier
compares it structurally and two proofs of one proposition look different
(rule I reads only marks):

```
def app [a: Prop] [b: Prop] (f: a → b) (x: a): b := f x

theorem late ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat :=
  app (h => (let y: q h := x; byComputing)) k
-- E-TYPE-MISMATCH: expected `q h`, but this has type `q k`
```

The same body checks with `(h: p)` written. A clause lambda and an
unannotated `let f := (h => …)` fail the same way
(`docs/reviews/SW-7732-probes/late.sw.txt`, `late2.sw.txt`).

Nothing at the binding can fix this: the type isn't known there. Nor can a
pass that marks the variable when the unknown is solved: the values that
hold the variable are already built, and the store of unknowns doesn't know
which context variables an unknown types.

## The change

Look the mark up when it is asked for, as the unifier already does for an
unsolved unknown (`meta_mark` reads the unknown's type).

- A unifier can carry a context's types: a new field,
  `Unifier::types: Option<&[Value]>`. `Ctx::u_typed` makes one that does,
  borrowing the context. It is what the comparisons of a context's own
  values use: `Ctx::unify`, the `undo::unify*` wrappers, and the checker's
  comparison of a found type with the expected one (`queue.rs`, `rows.rs`,
  `lift.rs`, `let_facts.rs`, `dot.rs`, `check/compare.rs`). `Ctx::u` is
  unchanged and carries none: some thirty callers keep it across a
  binding, which a borrow of the context doesn't allow.
- `unify::is_proof`, where the value's own marks say "unknown" and the
  value is a variable of the context (level below `types.len()`) applied
  to arguments only, reads `value::mark_of_type` of that variable's type
  as it now stands. A decided answer is used; "unknown" is as before.

Nothing is stored, so nothing goes stale: taking a solution back makes the
type unknown again and the next question says so. A variable above the
context (a binder the unifier opened) keeps the mark it was opened with.

## What it should do

- The three programs above check.
- A constructor's written result may name another proof for a type's proof
  parameter: `| Mk (h2: p): T p h2 0` in `type T (p: Prop) (h: p): Nat →
  Type`, since `T p h2` is `T p h`
  (`examples/accept/proof-parameter-in-constructor-result.sw`). It was
  refused, because the parameter it was compared with had no mark.
- A parameter typed late as data is still compared by value
  (`examples/reject/lambda-parameter-typed-late-is-data.sw`).
- Soundness is as it was. The mark is read from the variable's own type by
  the function `Ctx::bind` uses, so it is the mark the variable would have
  been given had its type been known at the binding; and the kernel checks
  the term whatever the elaborator decided.
- Cost, when the mark is unknown and the variable isn't a proof, which is
  nearly always: one read of the variable's type per question. `both_proofs`
  asks about the left value first and stops there, so a comparison whose
  left side is marked, or is not a variable, pays nothing. For a type that
  is still an unsolved unknown the read is one look in the store; for a
  type solved to data (`?a := Nat`) it is a `force` and a match on the
  type's head, with no function types walked.
- Measured, on `check --std --no-cache --timings=all List/Filter.sw`
  (2,233 declarations with what it imports), summing the report's steps:
  17,059,640 before the lookup and 17,092,062 with it, 0.19% more. 762
  declarations take more steps (the most, 338 on 79,314) and none takes
  fewer. So the question is asked far more often than "a variable typed
  late" suggests: a third of declarations have a variable whose mark is
  unknown and meet it on the left of a comparison at least once. Each
  answer is cheap; if the total matters, the answer can be kept per level
  for as long as no solution is taken back, as `meta_mark` keeps an
  unknown's.

## Limits

- Only the unifier asks. The kernel's `conv`, which the elaborator calls
  directly in a few places (`Ctx::conv_now`, `value::conv` in
  `equations.rs`, `lib.rs`, `partial.rs`), reads marks without the lookup.
  Those compare values to decide something the kernel then checks, so a
  miss is a refusal or a longer proof term, as today.
- A variable whose type is a projection or a cast stays unknown, as today.
- A unifier made by `Ctx::u` or from the elaborator
  (`Elaborator::unifier`, 79 call sites) has no types and behaves as today.
  Moving those that compare a context's values to `cx.u_typed()` is a
  follow-up.

## Decisions

None of Matt's: no syntax, no change to what the kernel accepts, more
programs accepted and none refused. It touches the unifier, so it is
reviewed before merging.
