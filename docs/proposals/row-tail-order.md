# The order of a row worked out from what handlers perform

SW-7986, 24 December 2026. A page, not a patch: the cause is not where
the tail is closed, so nothing was built. Read from `crates/elab/src/effects.rs`
on `lane/SW-7967` (`ab5e7fd9cf`) and from two traces
(`STITCHWORT_TRACE_UNIFY`, compiler of main `9e588d45b8`). Where a
statement comes from reading only, it says so.

## What happens

The test is [stateful-service-laws/4-two-abilities.sw.txt](stateful-service-laws/4-two-abilities.sw.txt):
a service in `{Throw ApiError, Fail, State Nat, Emit Text}` with its
routes inside it, and a theorem over `_` for the routes.

- A row an author writes is sorted when its type is read
  (`effects.rs`, the `labels.sort_by` on `AbilityInfo::order`: the
  library's abilities first, then by full name). The service's row is
  `Emit, Fail, State, Throw`.
- The routes' row is `{Throw, Fail | ?e}`. Each time a handler performs
  an ability the row doesn't list, `align` calls `extend`, which solves
  the unknown tail as that ability and a new unknown. The trace shows
  it: `solved ?0 := {State _ | _}`, then `solved ?5 := {Emit _ | _}`,
  and the row unknown of the call round the list takes what they made,
  `solved ?12 := {State Nat, Emit Text | _}`. So the tail is in the
  order of first use.
- In the theorem the tail meets a closed row first (`solve_tail`), and is
  what that row has left, in that row's order: `solved ?0 := {Emit Text,
  State Nat}`.

Two lists of routes, `Http.Routes {State Nat, Emit Text}` and
`Http.Routes {Emit Text, State Nat}`, are different types to the kernel,
so the list inside `respond` can't be the law's.

## Why closing the tail can't put it right

By the time the tail is closed, the order is in the terms. The first
`extend` commits `?e` to start with `State Nat`, and the operation just
performed is injected into the row as it then stands (`mapping`, a
`SigMap` built from the positions of the row's abilities). A later
ability can only go behind. Sorting at the close would mean undoing
solutions that terms already built depend on. (Read, not run.)

So the order has to be known before the first handler is checked, or the
handlers have to be checked again once it is.

## Options

**A. Check the call again with the tail known (recommended).** The row
unknowns here all sit inside one call, `Http.Routes.respond […]
request`: the first route's (`?0` above), extended as its handler is
checked, and the call's own (`?12`), which is made equal to it when the
list is checked. Which of them the second check has to solve from the
start, and so which call is the one to check again (the outermost whose
arguments hold them all, by this trace), is for the build to settle.
After that call's arguments are checked, look at what its row unknown
became. If two or more abilities were added by `extend` and they aren't
in sorted order, take the elaborator back to before the call (the
snapshot `check::infer::with_own_row` already uses for a lambda whose
row turned out to lack something) and check the call again with the row
solved from the start as those abilities, sorted, and a new unknown.
`RowNeeds::row` already builds exactly that row, sorted, with new
unknowns for the abilities' arguments. If the second check fails, keep
the first: then nothing accepted today is refused.

- *What moves:* the terms, and so the hashes, of every definition in
  which a call's row unknown gains two or more abilities out of sorted
  order. Not counted; a build would say (the hash dump in
  docs/testing.md, before and after, on std, the examples and the
  projects).
- *What it costs:* those calls are checked twice.
- *What doesn't change:* a row an author wrote; which programs check
  (by the fallback); what `run` prints, as far as reading goes: an
  operation reaches its handler through the ability's own eliminator,
  and every other operation is forwarded, so the position of an ability
  in a row decides which injection a `Call` carries and nothing a
  program can observe. That last claim needs showing by runs on every
  runner (the effect fuzzer's programs, before and after), not by this
  argument.
- *What it doesn't reach:* a row unknown that outlives one call (a
  `let`-bound list used by two calls, each adding an ability). The same
  check at the end of the declaration would, at the price of checking
  whole declarations twice; start with the call.

**B. Put off the injections.** `extend` records the abilities and the
`SigMap`s become unknowns, solved when the tail is closed, in sorted
order. One pass and no fallback, but it changes how every operation call
in an open row is built, and the unifier would meet rows whose shape
isn't known. Much the larger change.

**C. Leave the order and make the theorem's side follow it.** The
theorem's tail is solved before the goal is looked at, because the
property is an argument and arguments are checked first. Nothing
smaller than checking an application's result type first would change
that, and the law's result is `holds (…)` with `holds` the argument in
question.

## The 110 seconds

Not a loop. With the two lists at different types, `_` isn't solved by
comparing the calls, and the unifier goes on to compare the law's
conclusion with the goal after computing both: each is the request run
through `Emit.toListIn`, `State.run`, `Fail.recover` and `Throw.recover`
over a `match` that is stuck. A trace cut off at 45 s had 459,000
lines, the last 250,000 inside that one comparison, with 268
comparisons put aside and none of the outer ones answered. The desk's
version of the same failure answered after 26 s of CPU, as
`E-REWRITE-NOTHING`. I didn't find why this comparison of two stuck
handler trees takes so long (whether the record of pairs already found
different, `CallMemo`, is passed over while something is put aside is
the first thing to look at). It is its own fault, in the unifier, and
option A would hide it rather than mend it: with the orders the same the
comparison isn't reached.

## Decisions

None for Matt yet. For the orchestrator: whether to build A (a change
in the elaborator that generates kernel terms: Opus, with its own
review, hash snapshots re-recorded, and the effect fuzzer before and
after), and whether the slow comparison gets a ticket of its own.
