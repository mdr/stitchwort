# SW-6988 review: a plain `Bool` `if` re-read as `match` for `auto`

Opus review (15 Dec 2026) of the Sonnet lane's commit 3e67d83b3, "a branch
whose auto finds nothing is checked again as `match _: test with`", after
merging `main` into the branch. The lane overran and stopped without a
report; this review was then finished in the same branch.

**Verdict: merge with fixes.** The design is right and sound; it had one
blow-up (exponential in `else if` depth on a failing proof) and one way
of reporting a different error than today. Both are fixed in the
follow-up commit, with tests.

## What the change does

`if test then a else b` on a `Bool` test elaborates its branches with a
`_: Unit` binder: they carry no fact of the test, so `auto` couldn't prove
`side % 2 = 1` under `if side % 2 == 1`. The change checks the plain `if`
first; if an `auto` made in it would find nothing (or the check fails with
an `auto` error), it checks the source again as `match %if: test with |
True => a | False => b`, whose branches have `%if: test = True` / `= False`,
which `auto` already reads as the test's proposition (bool-as-proposition
§9: `(a == b) = True` as `a = b`, `!= ` as `≠`, `@[reading]` tests).

## Findings

### Soundness: no concern

No new term is built by hand. The retry is an ordinary `Expr::Match` put
through `check`, and the proof of `a = b` is whatever `auto` already finds
from `(a == b) = True` (the DecEq soundness reading, `%sameReads` for a
derived instance); the kernel checks the result as for any user-written
`match`. The scrutinee name `%if` can't clash with a user's name.

### Bounds: exponential on a failing chain (fixed)

Each plain `if` asked its own `auto`s eagerly and retried on failure, inside
the enclosing `if`'s plain attempt. For an `else if` chain whose last branch
has a proof nothing gives, each level failed plainly, retried as `match`,
and that retry re-checked the inner level, which did the same: 2^depth
checks. Measured on the lane's build, an 18-deep chain with a missing
proof field took **24.8 s** (0.5 s on main). The `undo.rs` rule ("attempts
form a finite tree", bounded per site) and SW-6971's memo are the
precedent.

Fix: a declaration counter, `Decl::plain_bool_ifs`, like
`unrefined_guards`: inside an `if` being checked plainly, inner `if`s are
checked plainly and not asked about their `auto`s; the outermost one asks
about every `auto` made inside it at once. Its retry checks the inner ones
with the counter back at zero, so each level does a plain check of its
subtree, a `match` check, and at most one more plain check: quadratic in
depth on the failure path, one extra `auto` search per obligation on the
success path (the eager check, which drops its proofs). The same 18-deep
chain now takes **0.54 s**; `examples/reject/bool-if-chain-bounded.sw`
(20 deep) pins it.

The eager check (`unprovable_since`) also used to run at every nesting
level, re-proving an obligation once per enclosing `if`; it now runs once,
at the outermost.

### Existing terms: unchanged where the first check succeeds

The retry fires only when the plain check fails or an `auto` made in it
finds nothing now. A program that checks today has every such `auto`
found, so nothing changes, provided the eager search finds what the
end-of-declaration queue would. One known gap between the two was a goal
that wants an enclosing unnamed `match`'s hidden equation (SW-6971): the
equation is bound by that `match`'s retry, after its arms. With the lane's
code the `if` then retried, the `match` form failed too, and the eager
error was returned as the `if`'s, so the enclosing `match` saw an error
rather than an unproved `auto` and might not take its own retry (the
probe `headedIf` did still check on the lane's build, so this wasn't seen
in practice, but nothing guaranteed it). Now a
failed retry checks the plain `if` again and returns it (see below), so
the enclosing `match` sees exactly what it did before. Covered by
`headedIf` in `examples/accept/bool-if-reads-equation.sw`.

Remaining, theoretical: if the eager search failed where the queue would
succeed, and the `match` form then succeeded eagerly, a program that
checks today would get the `match` term. I found no such case.

### Error messages: today's error (fixed)

The lane returned the eager search's raw error when the retry failed too.
The queue wraps a failure with `explain_obligation` (a `decreasing`
measure's explanation) and reports it at the end of the declaration, after
other errors may have been found. Now a failed retry re-checks the plain
`if` and returns its result, so the error, its position and its order are
today's. Checked: the 18-deep chain's output is byte-identical on main, the
lane's build and the fixed build.

The `match` retry also requires the eager search to succeed after it
(`bool_if_as_match` takes `queued`); before, any `match` that elaborated
was kept even if the `auto` was still unproved, giving a changed term for a
program that fails anyway.

### Hidden-equation memos and `cases` re-checks

The memos (`auto_equation`, `wanted_equation`) are keyed by the goal and
the hypotheses in scope; the retry adds `%if: test = True`, so a `match`
inside the branch gets fresh entries in the retry, and entries made during
the undone plain check stay true of that context. `auto_equation_failed`
(which suppresses a "name the `match`" suggestion) can keep a span noted
during an undone attempt; at worst a suggestion is left out. A `cases`
re-check or a hidden-equation retry re-checks the `if` as a whole: its
cost is bounded per check as above, and those retries are bounded by
their own memos.

### Scope

Covered: an `[auto]` argument (`half`), an omitted record proof field
(`make`), the std `auto` term (`evenOrNot`, `thenTerm`), in either branch,
nested `if`s (`nested`), `@[reading]` tests (`big`). `!=` already worked
before this change: it is decided as `≠` (`makeOther` elaborates through
the decided path, `eq.ifTrue`).

Not covered: an `if` whose branches aren't expressions (a statement `if` in
a `do` block, `IfBranch` without `as_expr`), and `if` inside a `decreasing`
body, which already binds `test = True` its own way. Match guards
(`| x if x == 3 =>`) go through their own path. None of these was in the
ticket; worth a ticket if an AoC day meets one.

### Smaller points

- `wants_test_fact` lists `E-AUTO` too, which is also the code of an
  internal error ("a found proof doesn't fit"); retrying on it is harmless.
- The success path pays one extra `auto` search per obligation inside a
  plain `Bool` `if` (the eager search's proofs are dropped). Keeping them
  would halve that but changes when proofs are found; left as is.
- The lane's commit message and docs were fine; `docs/syntax.md` now also
  says the retry is kept only if every `auto` then succeeds, and the bound.
