# Review: a second try of the termination check, and a huge number times a successor (SW-9263, SW-9265, SW-688)

Fable, 31 December 2026, by reading and with the branch's compiler. The commits are 7131b171a0, 52d990bd42 and c59640f918. Verdict for each: merge as it is.

## The termination check (7131b171a0)

If a group isn't accepted with each argument related to the innermost match's value, it is decided once more with, for a member's calls to itself, the relation to the parameter in the argument's own position.

By argument:

- Each relation in `own` is true: a constructor fits a match only if every field is that match's field variable or is pinned, and every match on the stack is an enclosing branch, so all the equalities hold at once. That covers lifted matches, inlined bodies, `let`, lambdas and several matches on one value.
- `max` of two labels on the same parameter keeps the stronger of two true ones.
- Pins aren't mixed across matches: a constructor's pins come from the constructor.
- Rule 3 (a one-field constructor round a strict part) goes through the old, innermost rule, and so does the first decision, which is unchanged.
- Each decision is one size-change analysis over every call, one graph a call, all arcs true; so accepting by either is sound.
- Running out in the second decision leaves the first one's answer and message.

By running:

| Probe | Result |
|---|---|
| 102 examples that expect E-TERMINATION | all refused |
| 16,000 random functions of three `Nat`s, against a program that runs every start state and finds loops | 2,270 accepted, 302 of them newly; none loops |
| 12,000 random functions over `Nat`, pairs and lists, 30 % in mutual pairs | 1,453 accepted, 92 newly; none loops |
| 21 loops written by hand (rotations of `Zero`, trees holding lists, `Vec` with a pinned field, records, a mutual pair, a proof of `0 = 1`) | all refused |

Less sure for indexed families and proofs, which rest on the argument and two probes by hand.

## `k * (j + x)` for k from 2^21 (52d990bd42)

It is what unfolding gives, by the kernel's rules R1 to R4 for `+`. The result is the folded call that `k * x` has always been, so comparing and reading back treat it as before. It fires only where the base is headed by a variable; for an unknown, a sum of two unknowns or a number the definition is unfolded as before. It is off with the `+` rule off, and natives don't run in the plain reference mode. No k of that size had a value before under the default limits.

15 true equations are proved, in both orders and with k written in several ways; 14 false ones are refused; and equations across the limit are answered rightly or run out of resources as before.

Not a fault of this change: with an unknown for the base (`u0 _` against `2097152 * (n + 2)`) the unifier still unfolds k times and runs out (SW-9272).

## A tail call that is given a lent value three times (c59640f918)

By argument only. Every owned position gets one copy of its own, the loan goes on at a position that borrows, and outside a tail call nothing changes. A mistake here would be a panic of the compiler's own check, not a use after free.
