# SW-2135: stage 1a, specialisation as wide as Lean's

Stage 1 of [native-strategy-survey.md](../proposals/native-strategy-survey.md) §6,
the first lane (D4058). The change is in `crates/rt/src/opt.rs`, the shared
optimiser of the erased IR, so the machine, native code and the playground all
get it. 12 Dec 2026, Speedwell, under other load (instruction counts barely move
with load).

**Verdict: the stage gate is met.** The core ten's geometric mean fell **16.5%**
in instructions retired by native code (the gate is 15%). Most of it is two
programs: octopus and matcher run in under half the instructions.

## What's specialised now

Before, `known_function` let a recursive function be copied only for a function
argument that captures nothing (a global, a partial application of constants, a
closure of no captures) or a constant dictionary, with at most 64 copies in a
program. Now (`Simp::specialise`, `Simp::shape`):

- **Capturing closures.** `xs.foldLeft 0 (acc x => acc + x * k)` calls a copy of
  `foldLeft` with the lambda's body in place of each apply and `k` as one more
  parameter. Captures that are constants stay in the copy.
- **Partial applications** of variables: `leftAfterWith table.get` passes `table`
  to a copy that calls `Map.get` directly.
- **Dictionaries built from variables**: a constructor of a one-constructor type
  with a function among its fields. The copy takes it apart where it's known and
  calls the methods directly.
- **Nesting**: a closure captured by a closure, three deep at most
  (`SHAPE_DEPTH`). Octopus's grid `map`, given a lambda that counts neighbours
  through a lookup closure, needs all three.
- **Lean's rule**: an argument with open values is specialised on only if its
  parameter is fixed (every recursive call passes it on unchanged) and the body
  only applies it, takes it apart, or passes it to a call, alone or captured by a
  closure passed to one (`only_applied`). Otherwise the copy would build the
  closure again.
- **Library loop entries.** A function that isn't recursive and isn't inlined is
  copied too (`Map.get`, which calls the loop `Map.Tree.get.%match1`), but only
  for an argument it passes on to a call (`passed_on`).
- **A closure applied where it's made** that is too big to inline is now a call of
  its lambda as a global function, taking the captures as more parameters
  (`Simp::lifted`). That is one frame, as the apply was, and builds no closure.
  Inside a copy, every apply of the pasted closure is one of these.
- **Constants arriving later.** A copy with open values called with constants for
  some of them (a function that called it was inlined with constant arguments) is
  specialised again from the original (`Simp::respecialise`), so the constants
  are put in as the old rule put them in. Texts and character lists are left
  open: put in a loop, a literal is built on every round (this cost disk 10% of
  its instructions until it was found).
- **Let floating**: `let f = (let a = e; closure of a)` becomes `let a = e; let f
  = closure of a`, so `f` is known to be the closure.
- **A safety net.** Each new copy is simplified as it's made (at most 8 levels
  deep, `EARLY_DEPTH`). A copy of the new kinds that builds more closures or makes
  more applies, counted where they're written, than the original plus the bodies
  of the lambdas put in it is left unused (`Cost`). This caught a copy of 2021
  day 15's `searchFrom.%step` that turned a lambda the original inlined into a
  closure holding the costs array. The array was then shared and copied on every
  update, and the program ran for minutes instead of 6 s. Copies of the old kind
  (known functions and constant dictionaries alone) skip the check, so they are
  made exactly when they were before, budget allowing.

## The budget

- `COPY_SIZE` (200) stays as the largest function copied.
- Copies may add as much code as the program's own size, or 32,768 units of
  `size`, whichever is more (`COPY_BUDGET`, `Cx::budget`). Each copy spends its
  body's size, so copies of copies come to an end.
- At most 64 copies of one function (`COPIES_PER_FUNCTION`), counting copies of
  its copies as its own. The old cap was 64 in the whole program. Once it was
  reached, even copies already made were no longer used; now a copy is reused
  whatever the budget.
- When the budget runs out, the call stays generic, silently. The survey asked
  for a note when that happens. Not done: no AoC or benchmark program comes near
  it (dijkstra made 41 copies and spent about 3% of its budget).

## Before and after

Instructions retired by native code (`task bench:instructions --runs 3`, medians,
`--against before`; "before" is this branch's base, f49e2fe5d, built the same way):

| Program | Before | After | Change |
|---|--:|--:|--:|
| memory-game | 14.68 G | 13.29 G | −9.5% |
| octopus | 22.23 G | 10.65 G | **−52.1%** |
| matcher | 58.29 G | 26.69 G | **−54.2%** |
| dijkstra | 15.63 G | 14.90 G | −4.7% |
| disk | 47.75 G | 47.59 G | −0.3% |
| bridge | 59.87 G | 52.71 G | −12.0% |
| pidigits | 13.44 G | 13.44 G | 0.0% |
| binary-trees | 20.68 G | 20.68 G | 0.0% |
| expressions | 155.95 G | 155.50 G | −0.3% |
| scan | 167.14 G | 166.99 G | −0.1% |
| **geomean** | | | **−16.5%** |

Applies of function values at program sites (`apply-sites` build,
`STITCHWORT_APPLY_SITES=1 run --machine`). "Before" is SW-6654's count, from
`main` at 46e60e64c. Every run's output matched `expected.txt`.

| Program | Before | After | Gone |
|---|--:|--:|--:|
| memory-game | 30,002,075 | 57 | 100% |
| octopus | 42,824,961 | 3,265,393 | 92% |
| matcher | 91,655,963 | 880,732 | 99% |
| dijkstra | 17,559,689 | 15,419,789 | 12% |
| disk | 22,834,506 | 17,884,508 | 22% |
| bridge | 32,043,749 | 14,088,599 | 56% |

The runtime's own applies (effect continuations, handler clauses) are unchanged,
as expected (D4059).

Memory-game lost all 30M of its applies but only 9.5% of its instructions: the
step it iterates is mostly array work.

## Steps and frames

A copy replaces a call of the original plus an apply per use with a call of the
copy plus a direct call or nothing (inlined). A lifted lambda's call enters the
one frame the apply did. So steps and frames can only fall, with two exceptions
in principle, neither seen:

- A copy is simplified with its own fuel (`FUEL` per body), so in a body near the
  limit, pasting in a lambda could leave less fuel for inlining that the original
  did.
- The budget could refuse a copy the old rule would have made, if new-kind copies
  spent it first. The budget is at least 2.5 times what 64 copies of the largest
  size could spend.

`run --machine --profile` on disk shows each function's calls equal or fewer
(`leftmostFit.λ`'s 4,050,000 calls gone, now inlined into `filterMap`'s copy).

No test records machine steps or frames of a program the change touches. The
step-count snapshots in `crates/cli/tests` are the checker's, which doesn't use
this IR. Two IR snapshots changed (`crates/rt/tests/it/snapshots`):

- `a_lambda_capturing_variables`: `Main.scale` and `Main.total` now call copies of
  `map` and `foldLeft` with the captures as parameters. `main`'s copies, made
  after inlining with constants, are as before.
- `determined_fields_are_rebuilt`: `Show.itemsAfter` is copied for the closure
  `x => show.toSource x`. The closure is no longer built and applied once per
  element; the copy applies the method directly, one frame per element instead
  of two.

Hash snapshots are unaffected: they hash checked terms, not this IR.

## Left for stage 1b

What still stays generic on the hot programs, from the `apply-sites` report:

- **Mutual recursion through a split-off match.** `Map.Tree.insertWith` and
  `remove` recurse through `%match1` helpers, so neither is directly recursive.
  Their function and dictionary parameters stay generic: disk's 8.1M + 2.3M
  applies, dijkstra's 1.5M. Specialising a group of mutually recursive globals
  together is the fix.
- **A parameter only applied, in a non-recursive function.** `Pair.compareWith`
  (dijkstra, 2.5M + 2.5M) is called with its comparison and applies it once. This
  stage copies non-recursive functions only for what they pass on.
- **Instances of compound types.** `List.decEq` given `List.instDecEq`'s lambda
  (octopus, 1.6M + 1.6M): the dictionary for `List Bool` equality captures the
  element's and isn't of a shape this stage takes.
- **Parameters known at no call**: `List.spanOnto` (bridge, 6.2M) and the parser
  helpers. They arrive inside a parse operation that `runFrom`'s handler takes
  apart (D4059's question), as SW-6654 said.
- **A note when the budget runs out**, which the survey asked for.

## Tests

New, in `crates/rt/tests/it/lower.rs`: `a_capturing_lambda_is_specialised_with_its_captures_as_parameters`,
`a_partial_application_is_specialised`,
`a_dictionary_built_from_a_variable_is_specialised`,
`copies_of_one_function_stop_at_the_budget` (70 call sites, 64 copies, 6 generic
calls).

## Review fixes (12 Dec)

From `docs/reviews/SW-2135-review.md`:

- **S1.** A refused copy for the new kinds of argument falls back to the copy
  for the known functions and dictionaries among them (`Simp::copy_for`,
  called twice from `specialise`). Test:
  `a_refused_closure_copy_keeps_the_copy_for_a_known_function`.
- **S2.** At `EARLY_DEPTH`, a copy that isn't plain is refused instead of
  made unchecked. No test: a chain of eight nested copies is hard to build
  small.
- **S3.** Lean's rule now applies to every argument that isn't a known
  function or dictionary, holes or not. A copy may not build a record of
  the shape's own type and constructor more often than the original
  (`Own`). Counting every constructor in `Cost` instead made memory-game 17%
  worse than before: its copies inline functions that build records the
  original only called. Test: `a_record_passed_on_is_not_rebuilt_in_a_loop`.
- **S4.** `Own` also counts the shape's own lambdas and partial
  applications' heads: a copy may build them no more often than the
  original (normally never).
- **S5.** The depth note strips copy numbers (`Std.List.map[empty][7]` is
  `Std.List.map[empty]`), names lifted lambdas "an anonymous function", and
  merges bodies of one name into one entry. Test:
  `the_depth_note_names_source_functions_not_copies` (native `it`), and a
  unit test of `shared::source_name`.

Running tests (native `it`, `specialised::`, machine against native, with
allocation traces): two captures used non-commutatively, two specialised
arguments each with a capture, and a captured array updated after the loop
(no array copies).

Instructions after the fixes (native, three runs, against before stage 1a):

| Program | Change |
|---|--:|
| memory-game | −8.9% |
| octopus | −52.1% |
| matcher | −54.1% |
| dijkstra | −4.5% |
| disk | −0.2% |
| bridge | −11.7% |
| geomean (six) | −25.7% |

**Text literals (F2).** Re-measured on disk. With texts kept in shapes,
native code ran 51.2G instructions against 46.4G. The IR of every global on
the hot path was the same, apart from an error message's path, and the
machine's count differed by 0.1%. So the 10% comes from native code
generation, and its cause isn't known. The exclusion stays, with the comment
saying so.
