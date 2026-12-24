# For the reviewer: `cases` on an empty type, and a carried hypothesis in a `match`

SW-7740 and SW-7730 on `lane/SW-7730`. The first review, of c770048d70, is
[SW-7730-match-and-cases.md](SW-7730-match-and-cases.md). The fixes are
d62824f0fc and the commit that adds this page. No kernel change.

Not in this lane's commits: SW-7775 (a refusal about a split's value shown
as a bare type mismatch) and SW-7731 (going into a helper's call before
taking it apart).

## The terms, in `crates/elab/src/cases.rs`

There is one new term, made by `no_values`, for a variable `e` in scope whose
type is data with no constructors, and a goal `G` that is a proposition:

| Type of `e` | Proof of `G` |
|---|---|
| `Void` | `Void.impossible [G] e` |
| another, `D` | `Void.impossible [G] (h x1 … xn)`, where `h` is a lifted helper whose body is `case e of {}` at type `Void`, and `x1 … xn` are variables in scope |

Why each part has its type:

- `case e of {}` has any type when `D` has no constructors; the helper gives
  it `Void`, closed, so nothing in the motive depends on `e` or on `G`.
- The `case` is at the top of the helper's own definition, the one place core
  allows it. The helper comes from `lift::draft` with the whole context as
  its base, as `contradiction`'s does through `family`.
- `Void.impossible: [P: Prop] → Void → P` is applied by `absurd`, which
  existed already. It would pick `Void.absurd` for data, but `no_values`
  returns before that when `G` isn't a proposition.
- The kernel checks the helper and the proof like any other. A mistake here
  is a refusal, not a false theorem.

`empty_variable` picks the variable: the latest one, unnamed ones included,
whose type forces to data with no constructors and whose declaration is
`State::Final`.

## When it is made

`cases_start` runs `usual_tries` (the tries there were before) and returns
their result if they succeed. Only if they fail, not fatally, and one of
their cases had an empty variable in scope (`Run::saw_empty`), it makes one
more try with `Run::last` set. In that try `no_values` runs after every other
closer in `node_closers`. If that fails too, its error is the one reported:
the usual tries' can be about an impossible case, or about running out of
cases inside one (`examples/reject/cases-splits-helper-call.sw` would say
`E-CASES-BUDGET`).

The last try isn't made where a failure tells the caller something
(`examples/accept/cases-failure-is-information.sw`):

- The goal holds an unknown that elaboration may still solve. The caller
  waits for it (`queue::tactic_or_wait`) or tries another way.
- It is written in the `t` of another `cases then t`, whose failure in a case
  makes that one go on without it. The outer one is told that a last try is
  worth making, and in its last try the inner one makes its own. This also
  covers an unknown that is in `t` but not in the inner goal.

So a `cases` that proved its goal in the usual tries proves it as before. A
proof whose first way failed on a `cases` and that was then elaborated
another way may now succeed the first way, with another term. d62824f0fc didn't
have this: `no_values` ran in the usual tries, last of the closers but before
the splits and `arithmetic`, and two existing examples got other terms
(`cases-waits-for`, `facts-refined-earlier-hypothesis`: a `Void` in scope
that `arithmetic` had used). The last try is the answer to that.

The cost: a failing `cases` with an empty variable in scope makes one more
try, of at most 64 cases. A usual try looks through the types in scope once
for each case it doesn't close at once, until it finds one.

## The `match`, in `crates/elab/src/matching.rs`

No new term form. When `lifted` refuses with `Kind::ScrutineesOverlap`,
`check_match_as_match` restores the state and calls `lifted` again on the
same `match` without the columns `without_carried` finds: a scrutinee that is
a `let`-bound name, with `_` or its own name as the pattern in every
alternative. Such a column tests nothing, and the arms refer to the name in
scope, whose type the generalisation refines as it does any hypothesis. The
result is what the user would get by deleting the column.

Both decisions there, to try again and to put the note about the column on a
missing case, are made only for an error whose place is this `match` itself:
one about a `match` inside an alternative is reported as it is
(`examples/reject/match-carried-inner-missing-arm.sw`,
`match-carried-inner-overlap.sw`).

## What the first review asked for

| # | Asked | Where the answer is |
|---|---|---|
| 1 | Build the empty case through a definition; no proof that closes today changes | `no_values`, `cases_start`. Its programs, and more, are in `examples/accept/cases-empty-in-scope.sw` (inside `∧`, `.flipped`, `byFacts`, a record's proof field, `Void`, in a type) |
| 2 | Report the second attempt's error unless it is the overlap again; check a missing case's columns | `check_match_as_match`. `examples/reject/match-carried-wrong-arm.sw` (`E-REFL`) and `match-carried-missing-arm.sw` (`E-NONEXHAUSTIVE`, with a note about the column and no arm to paste) |
| 3 | A type being declared isn't empty | The `State::Final` test in `empty_variable`; `examples/reject/cases-type-being-declared.sw`. By itself the kernel refuses a `case` on one: core's test `a_pending_member_is_not_empty_and_has_no_constructors` |
| 4 | `cases` doesn't make data | The `is_proposition` test in `no_values`; `examples/reject/cases-empty-data-goal.sw` |
| 5 | Order and hashes | The last try, above |
| 5 | A name another pattern binds | `without_carried`; `examples/reject/match-carried-name-rebound.sw` |
| 5 | Metrics | `retries.rs`, `match_carried` |
| 5 | `kept_matches` between the attempts | Not changed: no program was found where it matters |


## What was checked

- The prelude's hashes are byte for byte those main recorded in 19fd418b66,
  which doesn't have this lane's change.
- The hashes of the examples and projects named after `cases`, `facts`, the
  `match` forms and the `omega` ones: none moved but this lane's own two
  examples. The other examples' hashes were not run.
- Steps on `Doc/Ends.sw`, `Bool/Bool.sw` and `List/Positions.sw` of the
  library, against main's compiler: 779,990 both.
- Probes that check: the empty variable bound by a `let`, implicit, of a type
  with a parameter (`Never t`), in a conjunction whose other part mentions
  it, with `cases b` and with `cases then t`. Refused as before: `n = 5` with
  nothing empty in scope, and with a function from `Empty` in scope.
- `docs/proposals/proving-through-handlers/stuck/rewritten-hypothesis.sw` is
  accepted but for its `?`; `only-unauthorized.sw` still fails (SW-7731).

After the second review (its probes are in the examples above): the probes
main accepts are accepted, and `z1`'s `outer` has main's term again. The
hashes and steps above are from before that fix, which only makes the last
try rarer.
