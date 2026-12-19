# SW-6905: review of the held commit 588104323 (a number match on `k + x` in `walk_tree`)

Fable paper lane, 19 Dec 2026. Reviewed: commit `5881043238` on `lane/SW-6874`,
against `main` at `5860d8c140`. No builds or test runs; one probe of main's
release binary (below).

## Verdict

**Sound, with changes (small, none to the kernel).** And the ticket's premise
is wrong in a way that lowers the stakes:

1. **It is not a new reduction rule in the kernel's evaluator.** The new arm
   sits under `Term::NumCase(..) if numbers`, and `numbers` is `true` only in
   `walk_open`'s three calls, which only `conv_open_bodies` reaches, which only
   the lint trial calls (`crates/driver/src/live/term_diff.rs:447`). The
   unfolding caller the ticket names (`stuck_on_neutral`, line 7292 on the
   branch, 7817 on main) passes `numbers = false`, as do
   `stuck_on_proof_index` and `same_trees_of` (the kernel's and unifier's tree
   comparison); for them every `NumCase` still ends at `TreeEnd::Other`. The
   flag was already there at the branch's base.
2. **The rule it adds is one the kernel already has**, documented and tested.
   The machine's `branch_asked` (value.rs 3935-3937 on main) takes the default
   with the same test, `Some(last) if *last.value < k => default.clone()`;
   `docs/core.md` states it twice (line 136: "a `NumCase` on `k + x` … whose
   numbers are each below `k` … takes its default"; rule E, line 372: "a
   `NumCase` on `k + x` whose arms are all below `k` takes its default without
   looking at `x`"). The commit makes the lint trial's walk agree with
   evaluation, as its comment says.

So nothing the kernel accepts changes, no `docs/core.md` text is needed, and no
soundness example. What a wrong answer here could do is let `lint --fix` apply
a rewrite that changes a definition's meaning (the file is checked again by
the kernel afterwards, so no false theorem could result). The rule gives no
such wrong answer (evidence below).

Changes needed before merge:

- **C1. Two comments the commit left stale** in `walk_tree`: the comment above
  the `NumCase` arm still ends "Any other scrutinee (`k + x`) is left as it
  is", and `TreeEnd::StuckNum`'s doc says "stuck on the (forced) neutral
  scrutinee". Drafts in "Text" below.
- **C2. Tests for the half of the change the commit's test doesn't reach.**
  Its one test matches `n + 1` against `3`: `1 < 3`, so it exercises only the
  "stuck on a sum, compared arm by arm" path, never the new default path.
  Add, in `crates/driver/tests/projects/lint_fix.rs`:
  - *boundary refusal (the one that guards soundness):* `match n + 3 with
    | 3 => Some r | _ => None`, rewrite `Some r` to `Some (r + 1)`: must be
    refused. With `<=` in place of `<` the trial would send both sides to the
    default and accept a rewrite that changes the value at `n = 0`.
  - *default path taken:* `match n + 5 with | 3 => Some r | _ => None`,
    rewrite `None` to a convertible spelling: accepted; rewrite `None` to
    `Some 0`: refused.
  - *arm refusal on a stuck sum:* the commit's own source (`n + 1`, arm `3`),
    rewrite `Some r` to `Some (r + 1)`: refused.
- **C3. Rebase.** `git apply --check` against today's main: the `value.rs`
  hunk applies cleanly (offset +525 lines; `walk_tree` has the same shape and
  the same `numbers` flag); the test hunk fails only on context, since
  `lint_fix.rs` has grown at its end. Re-add the test at the end by hand.

Not needed: a kernel soundness example, `docs/core.md`, hash re-records (no
term or kernel behaviour changes).

## Evidence

### 1. Soundness of the rule

The rule: a `NumCase(x, [(k₁, b₁) … (kₘ, bₘ)], d)` whose scrutinee value is
`NatAdd(k, base)` with `kₘ < k` goes on with `d` in the same environment.

- **Meaning.** `NatAdd(k, base)` is `Succ` applied `k` times to `base`
  (`Value`'s doc, value.rs 37-40), so its value under any substitution for the
  variables and unknowns in `base` is at least `k`. The kernel refuses a
  `NumCase` whose numbers aren't strictly increasing with `m ≥ 1`
  (`E-MALFORMED`, core.md line 136), so `arms.last()` is the largest. With
  `kₘ < k` no arm's number can equal the scrutinee, whatever `base` is or
  becomes. The claim needs nothing of `base`: not that it is neutral, not that
  it is forced, not that it has no numbers left in it.
- **Every `Nat` representation.** A literal (`Value::Nat`) takes the existing
  arm above the new one. `NatAdd(k, base)` where `base` is itself a sum, a
  `Succ` constructor chain, a solved unknown that is now a literal, or the
  folded call `compare_lazily` builds: the walk reads only the outer `k`,
  which is a lower bound in each case, so it either takes the default
  (rightly) or stops as stuck where evaluation, which sums the layers with
  `native::view_with`, would have decided. That is the trial knowing less,
  never deciding wrongly. A `Succ` constructor chain around a variable is not
  matched by the new arm and stays `TreeEnd::Other` (refused), as before.
  `k = 0` or an empty arm list (neither made by the elaborator) can't take the
  default: `kₘ < 0` is false, and `arms.last()` is `None`.
- **Big naturals.** Both sides of `<` are `BigUint`; no narrowing.
- **What the default receives.** A `NumCase` binds nothing (core.md line 136;
  "An arm binds nothing" at the `StuckNum` comparison): the default is walked
  in the unchanged environment, where the scrutinee's slot still holds
  `k + x`. This is exactly `Control::Tree(next, env, stuck)` in the machine.
  A nested `NumCase` on the same variable inside the default meets the rule
  again with the same value. The motive and context substitution (the *apart*
  mark the checker gives `x` in the default) are the checker's, and aren't
  involved: the walk never marks a variable apart, so it only ever decides
  less than evaluation does.
- **Agreement with evaluation.** The machine's rule is the same test on the
  summed `k`; the reference evaluator is held to it by
  `evaluation_follows_the_table`
  (`crates/driver/tests/elaboration/number_patterns.rs:421`), which calls both
  on `405 + x` against arm `404` (default), `404 + x` and `403 + x` (stuck),
  `Succ (404 + x)` (default), and a `403 + ?m` that is stuck and then decided
  once `?m := 1`. A closed term never reaches the new arm: closed numbers are
  literals.
- **Probe of main's kernel** (binary at `5860d8c140`; `pick` has arms `3`,
  `7` and a default):

  | Statement, by `byComputing` | Result |
  |---|---|
  | `pick (x + 8) = 30` (default) | accepted |
  | `pick (x + 10²⁹) = 30` | accepted |
  | `pick 8 = 30`, `pick 7 = 20` | accepted |
  | `pick (x + 8) = 20` | `E-REFL`, counterexample `x = 0` |
  | `pick (x + 7) = 30` (k equals the last arm) | `E-REFL`, counterexample `x = 0` |
  | `pick (x + 2) = 30` | `E-REFL`, counterexample `x = 1` |

  So the kernel takes the default on `k + x` today, and only strictly past
  the last arm.

### 2. The other half: a sum not past the last arm is now "stuck", not "other"

Before, a `NumCase` on `k + x` with `k ≤ kₘ` ended the walk as `Other`, and
the trial refused. Now it ends as `StuckNum`, and `conv_open_bodies` compares
two such nodes (value.rs 8521-8542): same numbers, convertible scrutinees,
then each pair of arms and the two defaults, each in its own environment.

That is congruence for a function of the scrutinee: if the scrutinees are
equal and every pair of arms is equal for all values of the free variables,
the two matches are equal. It is sound whatever the scrutinee is; the
existing guard `!folded_call` on the neutral arm is about not stopping early,
not about soundness, and a sum needs none. It compares arms the sum can never
reach (arm `1` under `3 + x`), which can only refuse more. A `StuckNum`
against a leaf (one side went to its default, the other is stuck) falls to
`_ => return Ok(false)`: refused.

### 3. Order of reduction, Rule K, J casts, read-back

- **Order.** The rule is monotone in what is known about `x`: if `x` later
  becomes a literal `m`, `k + m > kₘ` still, and the literal arm picks the
  default too. The kernel's test for this is the `403 + ?m` case above. In
  the trial there are no unknowns to solve, and the walk's steps (take a
  decided arm, take the default past the last arm, stop) each replace a term
  by one equal to it, so the order they are taken in can't change a `true`.
- **Conversion.** `conv`, `same_stuck_trees` and the unifier call
  `walk_tree` with `numbers = false`; "opens by tree" still excludes any
  definition with a `NumCase` node (core.md line 370, limit G8 line 422). The
  commit cannot make conversion accept or refuse anything it didn't.
- **Rule K, J casts, SW-7299's readers.** These live in evaluation and
  conversion, which are untouched. SW-7299's derived readers use `NumCase` on
  a constructor's tag, which is a literal or a variable, not a sum; where the
  trial meets one it takes the existing literal or neutral arm.
- **Read-back.** The walk returns terms and environments to compare; it
  quotes nothing, and stores no value that evaluation wouldn't build.

### 4. Where the rule lives

Where it is now is right: `walk_tree`'s `numbers` path is the trial's reading
of a body that evaluation can't run outside a definition, and its contract is
"as evaluation takes it". The commit closes a gap between the two. It should
stay behind `numbers`; widening `walk_tree` for the kernel's callers (lifting
G8) is a separate, real kernel change with its own review.

One thing I'd leave alone: reading the sum with `native::view_with` (so
`Succ (404 + x)` and nested sums decide as in the machine) would make the
trial accept a little more. Nothing in the tickets asks for it.

## Text

No `docs/core.md` change: lines 136 and 372 already state the rule, and the
kernel spec doesn't cover the lint trial (`conv_open_bodies`' doc: "Used by
the lint trial only … never by the kernel").

Comment above the `NumCase` arm in `walk_tree` (replacing the present three
lines, and the commit's own three-line comment on the new arm):

```rust
// A `match` on number patterns, decided as evaluation decides it: a
// number takes its arm or the default, and `k + x` with `k` past every
// arm's number takes the default, since it is at least `k`. On a
// neutral value, or on a `k + x` that may still be an arm's number, it
// is stuck there. Any other scrutinee is left as it is.
```

`TreeEnd::StuckNum`'s doc:

```rust
/// A `NumCase` stuck on its (forced) scrutinee: a neutral value, or a
/// sum `k + x` with `k` no more than the last arm's number. Only
/// [`walk_open`]'s walks, the lint trial's, end here.
```

## Decision for Matt

**D4119: merge the held commit as an ordinary lint-trial change, once C1-C3
are done? [rec: yes]**

- *The problem:* the commit was held as "a new kernel reduction rule". It
  isn't one: the code it adds runs only in the lint trial's comparison, and
  the rule itself (a number match on `k + x` takes its default when `k` is
  past every arm) has been in the kernel and in `docs/core.md` since number
  patterns went in.
- *The change:* rebase the one-arm change onto main, fix two stale comments,
  add four small trial tests (three refusals, one acceptance), about 15
  minutes for a Sonnet lane. No kernel behaviour, spec text or hashes change.
- *What it should do:* `lint --fix` stops refusing convertible fixes inside a
  `match` on number patterns whose scrutinee is a sum such as `n + 1`
  (SW-6869's finding); today such a fix is reported as an unreadable shape.
  Estimated effect is small: it only matters for definitions shaped that way.

If Matt would rather not be asked this kind of thing: nothing here is a
kernel change, so by `CLAUDE.md` it could be the orchestrator's call.
