# SW-7374 review: the optimiser's second run over handler twins

Reviewer: Opus, 20 Dec 2026. Branch `lane/SW-7374`, commit d013a88f4f
(`opt::optimize_twins`, `direct::handlers::place_in`, the `direct::apply`
ordering, handler-removal.md §7 stage 5).

## Verdict: merge (with the one-line fix on the branch)

No miscompile found by reading or by probe. The design point (run the
second pass inside `direct::apply`, after the handler twins and before the
`{Partial}` twins) holds up: nothing the second run sees carries a
`%tick()` or a `{Partial}` obligation, and the compile-time `%directEntry`
answer is the run-time one by construction (the same `place_in` on the
same constant index). One latent bug fixed on the branch, in its own
commit: `optimize_twins` found `Direct.Step` by the *first* type of that
name, and a program may declare its own `Direct.Step` (namespace `Direct`,
`type Step`), lowered before the pass adds its type. It now takes the last
(`rposition`; the pass pushes `Direct.Step` then `Direct.Table`, and
nothing adds a type after). With the wrong type, the `Entry`/`NoEntry`
the run builds would be constructors of the user's type: `validate`
rejects it loudly when the arities differ, and when they happen to match
the `Known::Ctor` type check in `match_` no longer fires and a mistyped
cell survives to `sums` and native code. I couldn't build a program that
reaches the compile-time lookup *and* declares the type within the time
(the lookup fires only where a twin is copied for a known closure between
200 and 800 nodes); the fix is by reading, and the two collision probes
below agree before it.

## 1. Ordering and `{Partial}`

- `%tick()` is made only at `direct.rs` (the `{Partial}` translator); the
  first `optimize` and `handlers::apply` make none. `optimize_twins` runs
  between them, so no tick exists anywhere when it runs. Correct.
- It changes no global below `first` and no existing lambda: `Cx::note`
  takes and restores each body unchanged, `drain` starts at `first` and at
  `lambdas.len()`, and copies, lifted lambdas and reassociated lambdas are
  appended. So `facts.pure_partial` (indexed by global, computed before)
  still describes the same bodies, and every appended global reads as
  `false` (not a candidate): its `{Partial}` code, if any, keeps today's
  runner path.
- A handler twin is of code at the closed row, so a `{Partial}` call can't
  be inside one; a `{Partial}` *value* (a `pfix` built and returned) is
  data, which the first run already treats freely. `pfix_sites` later
  rewrites `pfix` builds wherever they are, including in optimised twins
  and their copies, exactly as before. `{Partial}` twins made later call
  handler twins as plain total functions. The guarantees of SW-7245 (every
  unread `{Partial}` call kept) and SW-7264 (runaway recursion stops at the
  depth limit) are about code made after this run and never optimised, so
  they hold; the probe `part.sw` (a `{Partial}` call in a handled loop, and
  a non-tail runaway) gives the same output and the same `E-RESOURCE`
  depth error with the run on and off, on the machine and natively.
- Odd but harmless: twins such as `collatz.body[handled]` are asked for
  (the function-value tables list every function used as a value,
  including `pfix` bodies), then left as `unreachable` bodies because
  nothing reaches them. The second run notes them as inline candidates of
  size 1, but nothing reached calls them, so none is inlined.

## 2. Compile-time `%directEntry`

- Same function as run time: `place_in(index, Listed)` is shared, the index
  is the literal argument, the table is the constant's `Ctor` of
  `Global(twin)`s, and `----` or an index past the listed part gives
  `None`, which is `NoEntry` both ways. `Entry(PartialApp(twin, caps))`
  is the run time's `Entry(Pap{twin, captures})`, captures in the same
  order. Constants (`params == 0`) and natives are left to run time, as
  they must be (a constant's value isn't `Fun::Global` of itself).
- New lambdas: the claim "no new lambdas for closures" is true for
  `closure()`'s constant captures and `Redirect`'s lambda copies (both
  switched off), **but not quite in general**: `reassociated` (bind
  reassociation) and nothing else still pushes lambdas in the second run.
  That's not a correctness problem. A closure of a new lambda has an id
  past the index's lambda part, so `place_in` gives `None` and both
  compile time and run time say `NoEntry` and take the residual fold. More
  generally the answer only has to be *a* correct path, not the same one:
  every listed entry is a correct twin of its key, keys never change
  meaning (existing lambdas aren't rewritten), and `NoEntry` is always
  correct. So even a rule that turned a closure into a different function
  value would only pick another correct path. Worth one word in the doc
  comment ("no new lambda from `closure` or `Redirect`").
- Tables aren't rebuilt after the run (`finish_tables` runs inside
  `handlers::apply`); a copy of a twin isn't listed, so it's never an
  entry. Shared tables are constants read by value, so sharing is fine.
- Captures re-evaluated from `Known::Fun` are closures of trivial values
  (`function_value`), so building them again costs allocation only. They
  are bound by `let` first so the `PartialApp` holds trivial values.

## 3. Totality

The second run uses the first run's rules on code of the same kind: pure,
at the closed row, with Abort paths as data (`Raised(op, s)`) that no
rule can drop while something reads them. The new IR forms it sees for
the first time: `%directEntry` (pure: a table lookup; `fold` leaves it
alone), `Direct.Step` constructors, and `unreachable` arms the pass puts
in matches on `Direct.Step`. The optimiser reads `unreachable` as "this
arm can't run" (`let_with`'s one-reachable-arm rule); that is the pass's
own claim about its matches and was already relied on by every later
pass. Nothing reorders effects, because there are none in this IR: the
order of operations is the order of `Direct.Step` threading, a data
dependency. The `fail.sw` probe (an Abort clause hit inside a copied
`many` step, the same through a closure stored in a record, and closures
from `{Partial}` results) agrees in all five modes.

## 4. Copying

- Copies of any function (twin or not) made from inside twins may be up
  to `TWIN_COPY_SIZE` (800) nodes; each is charged its original's size
  against `budget`, which is what is left of the twins' allowance, and
  `COPIES_PER_FUNCTION` still caps copies per origin. Inlining stays fuel-
  and depth-bounded. So copying terminates and is bounded by the
  allowance (at most the program's size or 32,768 nodes in all).
- `used_here` skips copies for an argument only passed on; it doesn't
  count `if`, `NumSwitch` or prim uses of the parameter, so a known
  constructor tested by `if` isn't copied for. Performance only.
- `[reuse]` variants: `reuse::apply` runs after `direct`, so copies get
  their own reuse analysis; the 2.7% loss on scan's `findAll` was from the
  copy being worse for reuse, not wrong. Performance only.
- Twin copies are named `…[handled][N]`, which doesn't end in `[handled]`,
  so `handlers::stats` (the `--profile` twin count and size) misses them,
  and `report_sizes` too. Finding below.

## 5. Agreement evidence

Tests (each `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2 nice -n 19`):

- native `it`: `handler_direct::` and `partial_direct::`: 34 passed
  (before the fix); after the fix, `handler_direct::`, `copy_model::` and
  `n4::` tests matching `handler`: 29 passed.
- rt: `partial_handlers::` and `direct::handlers::tests`: 4 passed.
- cli `running`: `copy_model_charges_match_machine_copies`: passed.

Probes (release binary, `run --machine` and `--native`, with
`STITCHWORT_DIRECT_OPT` 1 and 0, and `STITCHWORT_DIRECT=0` where noted;
outputs identical in every mode):

- the lane's `many`/`twice` program, and the same in namespace `Direct`
  with a user type `Step` of four constructors (arity-compatible with the
  pass's);
- `big.sw`/`big2.sw`/`big4*.sw`: a 200-plus-node `many` looked up through
  `%directEntry` in its twin, called from a recursive handled `outer`;
- `fail.sw`: Abort inside a copied step, a closure in a record called
  under the handler, `{Partial}` results captured (also `DIRECT=0`);
- `part.sw`: `{Partial}` calls inside a handled loop, and a non-tail
  runaway that stops with `E-RESOURCE` in every mode.

Not reached by any probe: a second-run copy in the 200 to 800 node window
for a known closure from a CLI program; that path is covered by
`handler_direct::twins_the_optimiser_simplifies_agree_with_the_run_off`
and the benchmark's `expressions` (answers checked by the lane).

## Findings

1. (fixed here) `Direct.Step` looked up by name finds a user type of the
   same name first. Better end state: `handlers::apply` returns the
   `TypeId` it made, rather than a name lookup.
2. Copies of twins (`…[handled][N]`) aren't counted by `handlers::stats`
   or `report_sizes`; `--profile`'s twin size understates what the twins
   cost after the second run.
3. The doc comment of `optimize_twins` and §7 say no new lambda is made;
   `reassociated` still makes them (harmless, see §2). Reword or switch
   it off too for consistency.
4. `used_here` misses `If`/`NumSwitch`/prim uses (performance only).
