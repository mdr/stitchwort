# A large number times something that is not known yet (SW-9443)

2 January 2027, on `bbb4b6a9ef`. For a decision on `crates/core`, which this lane did not change.

## What happened
`(2.pow 64 - 1) * (2.pow 64 - 1) == 5` was refused, as having run out of resources in `Nat.mul`. Nothing is open in
it, and the native multiplies two such numbers at once. But a literal gets its type (`Nat`, where nothing else says
so) one at a time, when everything else waits. Between the two, the first factor is `18446744073709551615` and the
second is an unknown, and the elaborator evaluated the product in that state.

`Nat.mul k x` recurses on `k`. `folds_mul` (`crates/core/src/native.rs`) keeps `k * x` as a call, but only where
`x` is headed by a *variable*. For an unknown, and for a stuck call, it is unfolded `k` times.

## The same cause before
| Ticket | What ran out | What was mended |
|---|---|---|
| SW-321 | `100000 * x` | `folds_mul`, for a variable |
| SW-6480 | `stream.drop n` with a numeral in `n`, when the unifier compared two calls unfolded | `unify/calls.rs`: a field of a written-out record is read first (a different road to the same kind of refusal, which the rule below would not cover) |
| SW-9265 | `k * (x + 1)` with a huge `k` | `multiple_of_succ`, for the same variables |
| SW-9443 | `k * ?`, an unknown | two places in the elaborator (below) |

## What was mended in the elaborator
It evaluated a product with an unknown in it in two places, and no longer does:

- **Showing a check that waits** (`Decide::display`, `DecideTerm::display`, `Append::display` in `check/`) computed
  the proposition for a message that is mostly never printed. It now prints it as written. The failure was dropped
  with `.ok()`, but running out is remembered in the budget, so the *next* step failed, somewhere else.
- **Filling in an arithmetic expression** whose parts are not all known (`NumberGroup::resume` in `numbers.rs`) now
  waits while a product has a first factor of at least 4096 and an unknown in its second.

Tried, each with two large closed factors: `+ - * / % .pow == < ≤`, `Int`, an `if`, a `match`, an interpolated text,
a list, a `let`, a type, a proof by `byComputing` and one by `byDecision`. All are accepted now. On
the compiler before, only expressions with such a product in them were refused; the other operations alone were not.

## What still runs out
`theorem f ∀ (xs: List Nat): 2.pow 64 * xs.length ≥ 0 := arithmetic` (E-RESOURCE, unfolding `Nat.add`). The second
factor is a stuck call, not a variable or an unknown. I did not trace which step unfolds it.
Any other place in the elaborator that evaluates a term with an unknown in it can meet the first case again.

## The rule that would cover them
*`k * x`, for a number `k > 0` and an `x` that is stuck, whatever it is stuck on, stays the call. Taking it apart
gives one step, `x + (k - 1) * x`.*

In `folds_mul` this is the pattern `Value::Neutral(Head::Var(..), _)` widened to any neutral value, an unknown
included. What needs looking at before that is done:

1. **An unknown can be solved.** A folded call whose `x` has since become a number must be computed when it is next
   forced. Values stuck on an unknown are forced again elsewhere, but `is_folded` values may not be.
2. **Unification.** `k * ?a` against `k * 3`, compared by arguments, gives `?a = 3`. That is right for `k > 0`, but it is
   a solution found where there was none before, so some terms may change.
3. **Comparing with a number.** `is_folded` unfolds one step against anything but another product. `k * ?` against a
   literal then unfolds step by step, as `k * x` does for a variable today (SW-9272 is a neighbour of this).
4. **Hashes.** Terms read back from values would show `k * xs.length` where they showed a sum of `k` parts.

With it, both mends in the elaborator would be unnecessary, though printing a check without computing it is right
anyway.

A second, smaller one: since running out is remembered, `.ok()` on an evaluation does not undo it. Any code that
evaluates only to show something, or as a guess, has to do it in a budget of its own.
