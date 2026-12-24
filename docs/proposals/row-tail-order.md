# The order of a row worked out from what handlers perform

SW-7986, 24 December 2026. First a page, not a patch: the cause is not where
the tail is closed. Option A was then built: see "What was built". Read from `crates/elab/src/effects.rs`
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

## What was built

Option A, at the end of a declaration's body rather than at each call:
one second check however deeply the rows are nested, so no doubling.
The paragraphs below are for the reviewer: where a term is made, and
where one is thrown away.

**Noting the rows** (`crates/elab/src/effects.rs`, `RowBirth`). Every
row that starts as an unknown is noted where it is made, with the place
in the source: a lambda's own row (`RowNeeds::row`, reached from
`check::infer::inferred_row`) and the row argument of a call
(`parameter_row_born`, from `check::checking::implicit_arg_in_tree`).
The list lives in the attempt state (`Attempt::row_births`) and is cut
with the unknowns on every undo.

**Reading them** (`rows_out_of_order`). When a body's attempt ends,
each noted row is read as it now stands. One whose abilities aren't in
a written row's order gives a seed: the place, whether it is a lambda's
own row or a call's row argument, which of those made at that place it
was, and the abilities sorted by the same key a
written row is sorted by (`AbilityInfo::order`). A row holding a
partial group's recursion signature is skipped.

**The second check** (`Elaborator::rows_in_order` in
`crates/elab/src/lib.rs`, called from `local_retries` in place of the
bare attempt). With seeds, the body is elaborated again from nothing:
the same reset the loop does between attempts
(`start_body_attempt`: unknowns, the helpers the last attempt declared
in the kernel, its local keys and builds), and also its warnings, the
goals, types, steps and references it left for the editor, and its
lint facts. In that attempt a seeded row is born holding all its
abilities, sorted, each with unknown arguments, then a new unknown:
`RowNeeds::row_with` builds the value, the way a lambda's row has been
built since SW-7886 when its body turned out to need an ability. No
other term is made differently: the calls into the row go through
`align`, `mapping` and `translate` as before, with different positions.

**Which attempt is kept.** If the second attempt checks, its terms are
the declaration's. If it fails, the seeds are dropped and the body is
elaborated a third time as the first was, and that result, terms or
error, is what the declaration gets: no term or message of the failed
second attempt survives, because the third starts with the same reset.
The second and third attempts each run with the declaration's limits
afresh (`Budget::start_attempt`) and their steps aren't charged to it.

**After a failure too.** A body that failed is tried with seeds as well
(not after an error no other way avoids, nor one that only says the
body is unfinished). Without that, a proof that repeats a service's
routes fails: the service's rows are now sorted, the proof's own first
attempt has them in the order it performs things, and the two don't
match (`Http.Tests.tallyingGetChangesNothing` in the library did).

**What isn't reached.** A row that gets its abilities from another row
already out of order, with no unknown of its own noted. None was found.

**Measured** (24 December, against the compiler of main `88eee95cfa`):

- *What moved.* In the library, 5 definitions of 235 files, all in
  `Http`'s tests (`Http.Tests.tallying`, its theorem, and three of
  `Http.Tests.Serve`); the second check was kept for all five. In 378
  loose files (every `.sw` under `examples/accept`, `extract`, `goals`,
  `soundness`, `docs/guide/examples`, `docs/reviews` and
  `docs/proposals` that names two library abilities or declares one),
  70 declarations in 31 files had a row out of order: 62 kept the
  second check, 8 kept the first. The projects (`tools/fmt`,
  `games/rogue`, `aoc`) were not counted.
- *Nothing refused.* For those 31 files, what `check` prints and its
  exit status are the same before and after, but for the guide's desk,
  which now has a theorem the old compiler can't check.
- *Run time.* Four programs whose terms moved print the same on `run`,
  `--machine`, `--reference`, `--native` and `--js`; the tests of the
  31 files pass the same on native code, the machine and the reference
  evaluator.
- *Cost.* A body with rows out of order is checked twice; one that
  fails, or whose second check fails, three times for each time it was
  checked before. That is three times as many checks as before at
  most, not three in all: the second check wraps each pass of the
  loop that admits helpers, and that loop is inside the body's other
  retries, each of which can run it again (the review's `p8`: six
  elaborations where there were two). Local functions
  nested 3, 6 and 9 deep, each with a row out of order, get one second
  check (`crates/driver/tests/elaboration/row_order.rs` counts them).
- *Those that kept the first check* (8 then; 9 of 74 on the same files
  after main's merge). All end their second check with `E-DUPLICATE`,
  and the three traced (`widened` in `examples/extract/effect-handlers.sw`,
  `served` in the guide's desk and in `docs/reviews/second-service/tools.sw`)
  have the same cause. In the first check a call's row argument can end
  up holding an ability the call's own type already names:
  `Fail.toResult (() => …)` takes `() → {Fail | e} a`, and inside a
  function in `{Env, Fail}` its `e` is solved to `Env, Fail`, the tail
  taking what is left of the row around it. Nothing looks at that row
  whole in the first check. Born with `Fail` in it, as the seed has it,
  the row `{Fail | e}` names `Fail` twice and is refused. So these keep
  the first check's terms and cost three checks. The seed's key was not
  the cause: it now tells a lambda's row from a call's row argument,
  and the count didn't change.
- *A seed on the wrong row can't pass unseen.* After a second check
  that succeeds, every seeded row is read again and must hold exactly
  its seed's abilities (`seeded_rows_hold_their_seeds`); otherwise the
  second check is thrown away like a failed one. It didn't fire on any
  of the files counted.
- *The names that moved*, read from the hash snapshots after main's
  were taken (`44df82203a`) and recorded again. In the library, outside
  `Http`'s tests: `Postgres.Connection.attempt`, `.rerunning` and
  `.transaction` (with their `match` helpers), `Postgres.Tests.booking`,
  `Sql.Migrate.command` (with five `match` helpers), `Sql.Migrate.written`
  and `Sql.Tests.noted`. Outside the library: in
  `examples/accept/sql-service.sw`, `onServer`, `serve` and `main`; in
  `effect-polymorphic-chains.sw`, `firstLongBookLogged` and two tests;
  in `extract/effect-handlers.sw`, `nested` and `stateThroughFail`; in
  `extract/effect-runtime.sw`, `askedChecked`, `askedIn`, `emittedIn`,
  `countedIn` and `countedChecked`; in `lambda-inferred-effects.sw`,
  `drawAndAsk`, `logThenDraw`, `typedParameter`, `failOrAsk` and their
  four tests. No project snapshot moved. Only those examples'
  snapshots were recorded again, not all of them.
- *What an author sees.* Hover and open goals show the sorted row
  (`Shape → {Amb, Log, Zed} Nat`, where it was `{Zed, Log, Amb}`).
- *Review.* [SW-7986-row-order-review.md](../reviews/SW-7986-row-order-review.md),
  with its probes. Its first finding, a handler of an ability the row
  around it holds too, is SW-8055.
- *Since SW-8287* a row argument that repeats an ability its call's type
  names is given no seed, so it no longer undoes the second check
  ([loop-rows.md](loop-rows.md)). `served` still keeps its first check.
- `STITCHWORT_RETRY_METRICS=trace` prints each seed: the place, whether
  it is a lambda's own row or a call's row argument, and the abilities.

## Decisions

None for Matt yet. For the orchestrator: whether to build A (a change
in the elaborator that generates kernel terms: Opus, with its own
review, hash snapshots re-recorded, and the effect fuzzer before and
after), and whether the slow comparison gets a ticket of its own.
