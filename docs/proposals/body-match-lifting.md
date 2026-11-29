# A `match` in a body, seen by the rest of the body (SW-5107)

**Status:** option A built (D3802, SW-5107, 29 Nov 2026): the repro, P6,
P9 and P10 check (`examples/accept/proof-through-body-match.sw`,
`proof-through-let-match.sw`, `proof-through-nested-match.sw`,
`instance-at-body-match-type.sw`); P3 is `examples/reject/body-match-calls-owner.sw`.
No existing hash moved. Follows SW-4990, which shipped the readable
`(match …)` and the note pointing to a local `def`, now reworded by why a
shown `match` wasn't admitted early.

**Summary.** A `match` written in a declaration's body is a placeholder
until the whole body is done, so a later part of the same body that has to
*see* what it computes (a `rewrite`, an instance at a type it computes)
fails. The same function written as a local `def` works, because a local
definition is admitted early when the body fails and the body is checked
again. **Recommendation: option A**, give a body-level `match` the same
treatment: on a failed attempt, admit the `match`es that refer to nothing
pending, alongside the local definitions, and check the body again. The two
spellings then follow one rule. No declaration in std, AoC, the roguelike
or `tools/` could change hash (there is one local `def` in all of them, in
a body with no proof).

## The problem

`examples/reject/proof-through-body-match.sw`:

```
type Fixed = { f: Nat → Nat, ok: ∀ (n: Nat) => f n = n }

def fixed (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n): Fixed := {
  f = match
    | Zero => Zero
    | Succ m => g (Succ m),
  ok = match
    | Zero => byComputing
    | Succ m => rewrite h (Succ m)
}
```

gives `E-REWRITE-NOTHING`, goal `(match …) (Succ m) = Succ m`. With `def f
(n: Nat): Nat := match n with …` before the literal and `f = f`
(`examples/accept/proof-through-local-def-match.sw`), it checks.

**Why.** `lift::draft` records each `match` as a *draft*: a frozen
metavariable applied to the variables in scope, which unification treats as
rigid (lift.rs module doc). `Elaborator::lift` turns the drafts into
helpers (`fixed.%match1`) only after the whole body is elaborated, so
nothing in the body can compute through one. Two things soften this:

- `await_helpers` (lift.rs): a comparison that fails only because of a
  draft is assumed and made again after lifting. So `byComputing` and plain
  type checks through a body `match` already work (P1, P2, P8 below).
- `preadmit` (local.rs), from `local_retries` (lib.rs): when an attempt
  fails, the local definitions that refer to nothing pending (and the
  `match`es *inside* them) are admitted as final definitions, and the body
  is elaborated again. A body-level `match` is never a candidate:
  `let mut ok = d.local.is_some() || inside;`.

So what fails is whatever must look *into* the computed value while the
body is elaborated: `rewrite` looking for its pattern, instance search at a
type the `match` computes, and anything else that reduces a term rather
than compares two.

### Today's behaviour, probed

Release binary at `4aa081c26`, one file each (scratchpad `SW-5107/p*.sw`).

| Probe | Body | Result |
|---|---|---|
| repro | the record literal above | `E-REWRITE-NOTHING`, goal `(match …) (Succ m) = Succ m` |
| workaround | local `def f` | checks |
| P1 | `let f: Nat → Nat := match …`, then `let ok: f 0 = 0 := byComputing` | checks (`await_helpers`) |
| P2 | theorem: `let f := match …`, `Witness f byComputing` for `f 0 = 1` | checks |
| P8 | `Witness 3 byComputing` for `∃ k => f 0 = Some k` | checks |
| P6 | theorem: `let f := match …`, `Witness f (rewrite h 1)` | `E-REWRITE-NOTHING`, goal `(match …) 1 = 1` |
| P7 | P6 with a local `def f` | checks |
| P9 | P6 with the `match` nested in another `match`'s arm | `E-REWRITE-NOTHING`, goal `(match …) 1 2 = 2` |
| P10 | `let ty: Nat → Type := match …`, `let x: ty 0 := 5`, `let y: ty 0 := x + 1` | `E-INSTANCE-UNKNOWN-TYPE`, "needs `Add ((match …) 0)`" |
| P11 | P10 with a local `def ty` | checks |
| P3 | the `match`'s arm calls the owner `r`, then `byComputing` for `f 0 = 0` | `E-REFL`, with the §2.5 note about inner `match`es |

P3 is the class no option fixes: the helper calls the owner, so it joins
the owner's group and computes only once the owner is final. A local `def`
that calls its owner behaves the same, with its own note
(`local::unfinished`).

## Options

### A. Admit body-level `match`es on a retry (recommended)

`preadmit` also takes a draft with `local: None` that isn't inside a local
definition, under the conditions it already checks for the others: its
body and type, zonked keeping frozen metavariables, have no unsolved
metavariable; it refers to no definition that isn't final (so not the
owner); every draft it calls is a candidate too; and a `motive_later`
check, if any, holds. The chosen drafts are resolved and admitted as today
(`resolve_batch`), and the resolved `match`es go in a new table beside
`decl.preadmitted`, keyed by the `match`'s span (a `match` has no name).

On the retry, `lift::draft_with` (every `match` site goes through it:
matching.rs, cases.rs, literal_facts.rs, two in lib.rs) looks the span up
before making a frozen metavariable. If found, and the helper's type at the
captures here is convertible with this `goal` (the guard against a span
elaborated in a different context, or twice), the call is the admitted
helper applied to its captures, as `local::admitted_call` makes it for a
local definition; otherwise it drafts as today. The `match`'s arms are
still elaborated on the retry (that is where its span is reached); only the
result is replaced. An inner `match` is found first, so the outer one's
admitted body already calls the inner helper.

- **What checks:** everything in the table that fails today except P3: the
  repro, P6, P9 and P10, and in general any body-level `match` (in a
  record literal's field, a `let`, an argument, an arm) whose helper
  doesn't call the owner, used later in the same body by `rewrite`,
  instance search, or anything else that reduces. Exactly the class a
  local `def` handles today, with the same exclusions.
- **What can't work:** a `match` whose body or type still has an unsolved
  metavariable after the failed attempt (its type is decided later in the
  body, and the failure came first); a `match` that calls the owner,
  directly or through a local definition that does (P3); a `match` inside
  a local definition that isn't admitted. The SW-4990 note stays for these,
  reworded to say which (calls `r`; or not finished when the body failed)
  instead of always suggesting a local `def`, which wouldn't help either.
- **Numbering.** `keys` numbers a batch's `match`es per prefix in source
  order. If the first `match` is admitted early and the second lifted at
  the end, both batches would call theirs `%match1`. So the final batch
  numbers its `match`es by source order among its own *and* the
  preadmitted spans under the same prefix: the numbers come out as if all
  had been lifted together, which is today's numbering for any declaration
  that admits nothing early. `signature_matches` stays the base, as now.
- **Hashes.** Names are not hashed (docs/core.md, "Hashing": "the
  declaration's own name … aren't hashed"), so numbering touches only
  display, paths and the editor. A helper's hash is its body's and type's,
  and a declaration that succeeds on its first attempt is never retried,
  so its terms can't change. The only declarations whose terms could move
  are those that today **fail a first attempt, succeed on a retry, and
  have a closed body-level `match`**: on their retry the `match` would now
  compute, which could solve an implicit argument differently. A retry
  happens only when a local definition is admitted (`preadmit` returns
  `false` unless one of the chosen drafts is local), and std, `aoc/`,
  `games/rogue` and `tools/` hold **one** local definition (`pick`, in
  `Aoc/Year2025/Day03`'s `Bank.best`, a clause body with no proof, which
  shouldn't fail a first attempt). So the count there is 0, at most 1.
  `examples/` has 43 files with local definitions; the `hash_stability`
  examples snapshot is the measure, and a moved hash there is accepted
  migration.
- **Cost:** about 60 to 100 lines in local.rs and lift.rs (the candidate
  test, the span table, the lookup in `draft_with`, `keys` taking the
  preadmitted spans), the repro moved to `examples/accept/`, a reject
  example for the P3 class, a `rewrite` and an instance probe as accept
  examples, and the guide's local-definition paragraph. Opus, about an
  hour of agent time; the ticket's 1-2 h estimate predates this note.
- **Risk:** low. It runs only on a path that today ends in an error, and
  it reuses `preadmit`'s tested candidate rules and `resolve_batch`. The
  new cost is one more attempt for a *failing* declaration with a closed
  body `match`, so an error in such a body takes about twice as long to
  report (in the editor, too). The span guard is the delicate part: a
  span reached twice in one attempt (a speculative elaboration undone and
  redone) must get the same helper, and one reached in another context
  must draft afresh; the type check covers both.

### B. Lift a body `match` eagerly, when it is closed

At `draft_with`, if the `match` just elaborated is already closed (no
unsolved metavariable, refers to nothing pending), resolve and admit it at
once, with no retry.

- **What checks:** a subset of A. A `match` closed where it is written is
  closed after a failed attempt too, while many are closed only later:
  instance and `auto` obligations are solved at `lift`
  (`solve_obligations`), and a `motive_later` check waits for the arms. The
  repro and P6 would check; P10 might not (`5: ty 0` may leave a numeric
  obligation open when the `match` is drafted).
- **What changes besides:** every passing declaration with a body `match`
  is elaborated differently, since unification now meets a definition
  that unfolds where it met a rigid placeholder and awaited it. std has
  about 3,800 lines with `match`, AoC 2,500, `tools/fmt` 5,500.
  Implicit arguments could be solved to unfolded forms, so hashes could
  move widely (migration, which doesn't count), but so could check times
  and, in rare cases, results, and only the broad tiers would show which.
- **Numbering:** helpers are admitted inner first, in elaboration order,
  before later `match`es have been seen. Source-order numbers need either a
  pre-pass over the body's syntax ranking every construct that drafts
  (`match`, clause lambdas, record updates, literal facts: a list that
  must stay in step with the elaborator) or renaming at the end.
- **Cost:** larger than A (the per-draft resolution, the numbering), and
  `await_helpers` stays for the drafts that aren't closed: two mechanisms
  for one question. **Risk:** medium to high, on the hot path.

### C. A provisional definition: let the draft unfold

Give the frozen metavariable a provisional body, the `match`'s case tree
in its context, which evaluation and unification may unfold (as for a
`let`), while the final term still gets the lifted call. No retry, and
nothing is admitted early.

- **What checks:** about A's class, decided where the value is used rather
  than where it is written.
- **What can't work, and why it's dangerous:** the elaborator would accept
  by unfolding a helper that the kernel might not unfold. If the helper
  ends up joining the owner's group (a metavariable in it solved later to
  something mentioning the owner), the kernel sees a pending member and
  refuses what the elaborator accepted: an internal-error class of failure.
  Guarding it means re-deciding "refers to nothing pending" at every
  unfolding, with the answer allowed to change afterwards.
- **What changes besides:** as B, every passing body with a `match`.
  Unfolding case trees inside unification where a rigid comparison was
  cheap could also cost time.
- **Cost:** high (evaluator support for a metavariable with a body,
  instantiating `extra`, the guard). **Risk:** high, and near soundness of
  the elaborator–kernel agreement. Its one gain over A is no retry on the
  error path.

### D. Keep today's note only

Nothing new checks; the note (SW-4990) tells the user to write a local
`def`. Cost none. The cost is permanent: two spellings of the same function
behave differently in a proof, and the user learns which from an error.

## Recommendation

**A.** The end state it gives: *a helper that refers to nothing pending is
available to the rest of its body, whichever way it was written.* A local
`def` and a `match` follow one rule, through one mechanism (`preadmit`),
with one set of exclusions (calls the owner; not finished), each with a
note saying which. Numbering stays source order, as §2.4 promises, and no
hash moves for any declaration that checks on its first attempt.

B gives a strict subset of what A checks while changing how every passing
body elaborates, and leaves two mechanisms side by side. C's end state
would be the most direct ("a `match` is a definition from where it is
written"), but it only pays if it also replaced `preadmit` for local
definitions, which means unfolding recursive helpers provisionally: a
larger redesign, close to the elaborator–kernel agreement, to save one
retry on bodies that are already failing. If retries ever measure slow in
the editor, C is the place to look then; nothing in A stands in its way.

## D question

**D3802:** let a `match` in a declaration's body be admitted early, as a
local `def` is, when the body fails and the `match` refers to nothing
unfinished, so a `rewrite` or an instance later in the same body can
compute through it (option A)? Today the repro and three variants fail;
afterwards all four check, and only a `match` that calls its own
declaration still needs that declaration finished. No std, AoC or
roguelike hash moves (estimated: they have one local `def`, in a body
with no proof). [rec: yes]
