# Row order: abilities that only stop come first

Status: proposal (SW-8067), 24 December 2026. Not built. Follows SW-8045
(`docs/reviews/SW-8045/`) and sits beside `row-tail-order.md` (SW-7986).

## The problem

A row is an ordered list in the kernel. A written row is sorted when it is
read (the library's abilities first, then by full name), and an open row
keeps its written abilities first and its tail after. So a service
declared in `{Throw ApiError, Fail, State Nat}` is `[Fail, State, Throw]`,
and the same abilities reached through Http's `{Throw ApiError, Fail | e}`
are `[Fail, Throw, State]`. Programs never notice: the elaborator moves a
computation from one order to the other. Proofs do: round a handler that
decides something (`if … then Http.refuse …`) the move stays in the goal,
and a lemma about the handler no longer fits its route (SW-8045). In the
trial that cost each route a proof written in place.

## The rule

**An ability none of whose operations can be resumed sorts before every
other ability.** The sort key of a written row becomes (resumable or not,
library or not, full name) where it is (library or not, full name) today.
Nothing a user writes changes.

**How the compiler knows.** It computes it from the declaration: every
operation's result type is `Empty` (and there is at least one operation).
That is a comparison with the kernel's `Empty`, made once where the
ability is declared (`AbilityInfo::order`, `crates/elab/src/lib.rs`), not
a name. In the library it picks `Fail`, `Throw` and `Abort`; not `Each`,
whose `fork` resumes. A user's own `Abort`-like ability gets the same
place with nothing to write, and a library's row `{Quit, Fail | e}` over a
user's ability fits the same way.

**Why this property and not another.** It is the one that the prefixes
have in common. Of the open rows in the library's signatures, the ones
that name two abilities before the tail are `{Throw ApiError, Fail | e}`
(25 signatures) and Net's `{Net, Clock, Entropy, Fail | e}` (14); the
others name one. And it is where the pain is: a handler stops being a
plain value, and its moves stop computing away, when it may refuse.

## The alternatives

- **An attribute on the declaration** (`@[first] ability Fail where …`).
  The same effect for the library, but a user must know to write it, any
  ability can claim it, and two that do are back to names. Worth having
  only if the computed rule proves too narrow.
- **The library's own prefix order** (sort a row the way the library
  function it is passed to wrote its prefix). A written row isn't read at
  a call: it is a type on a declaration, used by many callers.
- **Names** (`Std.Fail`, `Std.Throw`). The experiment in SW-8045 did this.
  Ruled out: text, and nothing for a user's ability.

## What it does not fix, and the general rule

No sort order makes every prefix fit. `{A, B | e}` meets a written row
with no move exactly when `A` and `B` sort before everything in `e`. This
rule makes that true for the stopping abilities over any tail without
one. Still moved after it:

1. a tail that itself holds a stopping ability sorting before the
   prefix's (`{Throw ApiError, Fail | e}` with `Abort` in `e`);
2. every prefix of a resumable ability (`State.run`'s `{State s | e}`
   under `Env`, `Sql`'s, `Net`'s four). SW-7986 covers these where the
   row is inferred; a written row is still moved.

The rule that would end it for every library is not about order: make
two moves in a row one move, and a move to the same order no move
(`translate m₂ (translate m₁ c)` is `translate (m₂ ∘ m₁) c`; the identity
is `c`), where the evaluator meets a move round a stuck computation. The
SW-8045 goal, moved there, back and there again, would then be the
lemma's single move. That is a change to how terms compute, with a paper
and a kernel review of its own; I haven't costed it. I recommend this
rule now, because it removes the case the service work hits daily, and
the fusion rule only if case 1 or 2 turns up in a real proof.

## With SW-7986 and SW-8055

SW-7986 sorts an inferred tail by the same key (`AbilityInfo::order`), so
it follows the new order with no change of its own: one definition of
the key, read in three places in `effects.rs`. SW-8055 stops a tail from
standing for an ability its row already names (`{Fail | e}` with `Fail`
in `e`). They pull the same way: with `Fail` taken out of `e`, and
`Fail` first, `Fail.toResult (() => …)` inside a function in `{Env,
Fail}` has `[Fail, Env]` on both sides and nothing to move. Neither needs
the other to land first.

## What a reader sees

Rows print in kernel order, so goals, hover and messages show
`{Fail, Throw ApiError, State Nat}` where they showed `{Fail, State Nat,
Throw ApiError}`; source and generated docs keep the order written. The
"moved to a row in another order" note of SW-8045 stays for the cases
above. Its reject example now checks and becomes an accept example;
chapter 13 and `Http.RouteLaws` lose the paragraph saying a handler's
lemma doesn't fit its route.

## Cost

The terms change of every declaration whose row holds a resumable
ability that sorts before `Fail` or `Throw` today (`Clock`, `Each`,
`Emit`, `Env` and `Entropy` before both; `Files`, `IO`, `Net`, `Parse`,
`Sql` and `State` before `Throw`): hashes move widely, and the check
cache's row entry gains the new field. Not measured
across the library or the applications: the experiment checked the
SW-8045 example and the trial (31 theorems audit clean, each route's
proof the handler's lemma, rules 1 and 2 in 47 lines).

## Decision

Sort abilities whose operations all return `Empty` first, computed from
the declaration, with no attribute and no new syntax? Recommended: yes.
