# Laws about a service whose handlers keep state

**Status:** built (SW-7967, 24 December 2026), with nothing in the compiler or in the
laws changed, for one ability; for two or more since SW-7986 (the last section). Probes: [stateful-service-laws/](stateful-service-laws/),
each run on main of 24 December (`9e588d45b8`).

## The problem

`Http.Routes.everyRespond` (SW-7941) is stated for any row, but couldn't
be used on a service whose handlers perform `State`: its routes sit
inside `respond`, and applied as chapter 12 applies `everyAnswer` the law
doesn't match the goal ([probe 1](stateful-service-laws/1-plain.sw.txt)).
The earlier lane named four causes: the list can't be named, the
compiler doesn't find it, written again its row isn't worked out, and
the service's row and the library's differ in order.

## What is really in the way

Only the last. A closed row is kept sorted: the service's
`{Throw ApiError, Fail, State Nat}` is `Fail, State Nat, Throw`. The
library's `{Throw ApiError, Fail | e}` at `e := {State Nat}` is `Fail,
Throw, State Nat`. So inside `respond` a conversion sits round the call
of `Http.Routes.respond`, and in the theorem another sits round
`respond` where `Http.answer` takes it. The goal holds
`back (there (respondUnchecked routes request))`, the law gives a fact
about `respondUnchecked routes request`, and on a call that is stuck
(`request` is a variable) the two conversions don't compute away.

The other three follow from it. The unifier already compares two calls
of one definition by their arguments before it unfolds them
(`crates/elab/src/unify/calls.rs`, `same_calls`), which is option (a);
it never got that far because the calls weren't head to head.

## The choice: (c), a law over the service's own function, by how its property is written

The law's property can carry the conversions itself. Its `answer` is a
thunk with the routes' row. Written as

```
(answer =>
  let service: () → {Throw ApiError, Fail, State Ledger} Response := () =>
    settings.guard request
    answer ()
  (State.run ledger (() => Http.answer (_ => service ()) request)).fst = ledger)
```

`service` is the body of `respond` with `answer ()` where the routes
were, typed as `respond` is. The type on the `let` makes the compiler
put the same two conversions round `answer ()` as it put round the
routes in `respond`, so the law's conclusion is the goal with
`respond`'s list for `routes`, and `_` for the routes is solved with
it ([probe 2](stateful-service-laws/2-own-type.sw.txt)). A guard before
the routes goes inside `service` too.

**The two programs.**

- `docs/reviews/third-service/ledger.sw`, the service unchanged, gains
  `getChangesNothing`: a `GET` leaves the ledger as it was, for
  `respond` itself, any settings, address and ledger. Seventeen lines of
  proof, six of them the property. The file checks in 9.5 s of CPU, 8.6 s
  without the theorem.
- The guide's desk, `docs/guide/examples/desk.sw`, has no theorem yet.
  `lookingWritesNothing` (a `GET` leaves the disk as it was) checks only
  with its routes given a name (below), in
  [6-desk-named-routes.sw.txt](stateful-service-laws/6-desk-named-routes.sw.txt):
  12.1 s, 11.2 s without.

**What it doesn't do: two abilities of the service's own.** The desk's
handlers perform `State Desk` and `Files`. Inside `respond` the list's
`e` is worked out from the handlers and is in the order they first use
them, `State Desk, Files`. In the theorem `e` is what is left of the
sorted closed row, `Files, State Desk`. The two lists have different
types and `_` isn't solved
([probe 4](stateful-service-laws/4-two-abilities.sw.txt): with the two
lines of one handler swapped it checks; as written the check ran for
110 s and was stopped). With one ability there is only one order.

For those services the only form that checks today has the routes as a
named list over the operations their handlers use, the second form of
(c):

```
def routes (desk: () → {e} Desk) (save: Desk → {Fail | e} ()): Http.Routes e := […]

def respond (settings: Settings) (request: Request): {Throw ApiError, Fail, State Desk, Files} Response :=
  settings.guard request
  (routes (() => State.get ()) (.save settings)).respond request
```

The theorem gives the law the same expression,
`routes (() => State.get ()) (.save settings)`, so `e` is worked out
the same way in both places. The type of `routes` names no ability, so
it stays inside D1160 and D4186. But it reshapes the program for the
sake of the proof, which proving mustn't do, so the guide's desk stays
as its author wrote it and the gap is language work (SW-7986).

## What fell

- **(a) Comparing two calls by their arguments first.** Already there.
  No change is needed, so nothing moves for programs that check today.
- **(b) An order of rows, or a conversion that computes.** A conversion
  can't compute on a stuck call without a new rule in the kernel. An
  order can't make a closed row and an instance of an open one agree
  for every library signature: the open row's own abilities come first
  whatever the order. What could change is the tail: solved from uses,
  it could be put in the sorted order when it is closed. That would let
  the desk keep its list inside `respond`, as the ledger does. It is a
  change in the elaborator that moves the terms of every definition
  whose row has an inferred tail of two or more abilities; not built
  here, and where the tail is solved wasn't looked at beyond the trace.
- **(d) Splitting `respond` into the routes and the guard round them.**
  Works for one ability (the routes' fact, then one `match reify` on the
  guard), but the ledger needs no change at all with the guard inside
  `service`, and it doesn't help with two abilities.
- **Splitting off the guard in the proof first** (`match reify (() =>
  settings.guard request)`, then the law with `_`): the goal is then
  computed past the list and `_` isn't solved
  ([probe 3](stateful-service-laws/3-guard-split-first.sw.txt)). With a
  named list it works.
- **Making `respondUnchecked` opaque** (the earlier lane): no help, as
  the conversions are outside it.

## Risks

- The form rests on the elaborator putting the same conversion in two
  places. Two theorems in `std/Http/RouteLaws.sw` hold it in place:
  `Http.Tests.countingGetChangesNothing` (list inside the service, a
  guard, `_`) and `Http.Tests.tallyingGetChangesNothing` (two abilities,
  named routes). A change to rows or the unifier that breaks the form
  breaks the library's check.
- Without the type on `service` the error is a mismatch of two terms
  that print the same, and with two abilities and `_` it is
  `E-REWRITE-NOTHING` at the first `skips`, or no answer at all. Neither
  says that rows differ in order.
- A bare operation given as the first argument of such `routes`,
  `routes State.get …`, fixes `e` as `{State Desk}` alone and the next
  argument is refused for performing `Files`
  ([probe 5](stateful-service-laws/5-bare-operation.sw.txt)); written
  `(() => State.get ())` it checks.

## What follows

SW-7986: give an inferred tail the order a written row gets, so that a
service with two abilities keeps its list inside `respond` and has its
theorem over `_`, as the ledger does. Probe 4 is its test, and the
desk's theorem over `_` its goal. It changes generated terms and gets
its own review.

Built ([row-tail-order.md](row-tail-order.md), "What was built"). The
guide's desk, unchanged, now ends with `lookingWritesNothing` over `_`,
and probe 4 is `examples/accept/row-order-two-abilities.sw`. "What it
doesn't do" above describes the compiler before that.
