# SW-7002 review: `auto` proves goals from their parts (`by_parts`)

Reviewer: Opus paper lane, 15 Dec 2026. Diff: `main...lane/SW-7002`
(commit 7b5dfa1de). Code read; one probe with the lane's release binary.

**Verdict: merge.** Two optional small fixes below (F4, F5); neither blocks.

## 1. Soundness of the built terms

The congruence term (`congruence`, `crates/elab/src/auto.rs:645`) is right:

- `Term::Ctor` carries fields only; the data type's parameters come from
  the annotated `Term::Eq(Some(ty), …)` in the motive's body, which the
  kernel checks each constructor against (`check_ctor`/`start_ctor`,
  `crates/core/src/check.rs:852`, env built from the type's parameters at
  `check.rs:932`). So `Pair A B` and parametrised records get their
  parameters without the term naming them.
- The motive is `λ y p. C left = C done[i := y]` under two binders: `y` is
  `Var 1`, `p` is `Var 0`, and every outer term is shifted by 2. At
  `y := xi` it is the accumulated proof's type (`done[i]` is still
  `left[i]`), and `J` gives `C left = C done[i := yi]`. Fields that unified
  stay `left[i]`, convertible with `right[i]` once the unifier's solutions
  are read back, which happens before quoting.
- A field's equation is at its type evaluated with the parameters then the
  earlier fields (`auto.rs:615-620`), the same order as the kernel's env.
  Since `later_types_mention` excludes any constructor with a dependent
  field, only the parameters matter, so dependent fields can't get a wrong
  congruence. Implicit or proof fields are ordinary fields here; a proof
  field that depends on an earlier field (the `Both` record in the example)
  excludes the constructor.
- `P ∧ Q` is `Term::ctor(And, 0, [p, q])`, checked against the goal.

Probe (`stitchwort check`, lane binary): `(a, (b, c)) = (x, (y, z))` from
three equations (nested, two levels), `Succ a = Succ b`, a parametrised
record `Box Nat` with one field already equal, and
`(a, b) = (x, y) ∧ y ≠ 0`: all accepted, kernel included.

## 2. No existing proof changes

- In `prove` the step sits after every other step, after the
  `false_as_written` return and right before the `E-AUTO-STUCK` error
  (`auto.rs:435`). Every earlier step returns, so a goal reaches it only
  where `prove` would have failed. `from_facts` (where `arithmetic` runs
  for `omega_for_auto` modules) is tried on the whole goal first, so a
  conjunction `arithmetic` proves whole keeps that proof. The commit
  reports hash_stability prelude and examples unchanged.
- **F1 (note, no fix).** Callers that run `prove` speculatively can now
  take another route, because a goal that failed now succeeds:
  `unprovable_since` drives the bool-`if` retry (`check.rs` ~11136-11160:
  a plain `if` whose branch `auto` failed is checked again as
  `match %if`) and `cases then t` (`failing_obligation`). A program
  accepted today only through the retry, whose goal is a conjunction or
  constructor equation with every part provable without the test fact,
  would now keep the plain `if`, giving a different term and hash. That
  only widens acceptance, and none shows in prelude or examples hashes;
  AoC and roguelike hashes aren't snapshotted, so Overmind's rolling
  check is where it would show. Verifier: run all hash_stability
  snapshots.
- **F2 (note).** Errors change where some parts are proved
  (`Parts::OneStuck`): the error is now the failing part's, with "it is
  part of `…`". That part may be `E-AUTO-FALSE` where the whole goal used
  to be `E-AUTO-STUCK`; `records.rs:1639` then reports it as "…, so
  `field` can't be filled" instead of `E-RECORD-FIELD`. I think that's an
  improvement; it's an error-only change. No caller branches on
  `E-AUTO-STUCK` other than `records.rs:1657` (adds a note), and none of
  the `E-AUTO-NONE` checks (`logic.rs`, `check.rs`, `decide_match.rs`)
  are on `prove`'s results.

## 3. Bound and cost

- Depth is bounded: each part costs `LEVEL`, `by_parts` stops at
  `depth + LEVEL > MAX_DEPTH` (8 levels). Successes are unaffected in cost.
- **F3 (note).** Failures cost more: a failing conjunction or constructor
  equation now also searches each part, and in an `arithmetic` module
  each part runs `from_facts`' `arithmetic` budget again. Speculative
  callers (`unprovable_since`, `cases then`, the bool-`if` retry) pay it
  each time. The doc comment's "each part is smaller than the goal"
  (`auto.rs:500`) holds only for the goal as written: parts are taken
  from the *forced* goal, so a definition that unfolds to a conjunction
  of further such definitions can give up to 2^8 part searches (more
  for wide records). Bounded, but not linear in what the user wrote.
  Worth a line in the doc comment; a timing on something real is
  Overmind's.
- **F4 (optional fix).** After the first part fails, the loop still
  proves the rest (`auto.rs:536`) only to decide between `OneStuck` and
  `NotTried`. Once one part is proved and one has failed, the outcome is
  settled (`OneStuck`), so the loop can stop there, saving the remaining
  parts' searches on every failure. (If the first part fails, one more
  success is still needed to tell, so the saving is from the second
  failure on.)

## 4. The transaction

Everything is inside one `attempt` (`auto.rs:512`): the shape's field
unifications (which may solve unknowns) and every part's proof. Any
`Ok(None)` return, including the `OneStuck` path, restores the snapshot;
only a fatal (resource) error escapes without restoring, as everywhere
else in `auto`. Inner field unifications use their own nested
`attempt`, so a failed one leaves nothing.

- **F5 (optional fix).** A non-fatal `Err` from `congruence_shape` or
  `congruence` (an `eval`/quote failure) is restored but then returned by
  `by_parts(...)?`, so it would replace the goal's `E-AUTO-STUCK`. In
  practice those paths only raise resource errors (fatal), so this is
  latent; mapping a non-fatal error inside the closure to `Ok(None)`
  would make it robust.
- Minor: the "no indices" test is `ctors()[c].result.is_empty()`
  (`auto.rs:599`); `data.indices.is_empty()` would say it directly.
  Equivalent today.

## Docs

`docs/syntax.md`, `docs/guide/10-proofs.md` and the `auto` doc in
`Decidable.sw` are updated and match the behaviour; the accept and reject
examples cover pairs, records, an omitted proof field and a nested
conjunction.
