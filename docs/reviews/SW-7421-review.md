# SW-7421 review: folding a call whose arguments are all known data

Reviewer: Opus (paper lane), 21-22 Dec 2026. Code reviewed: `git diff
main...lane/SW-7421`, final code b741828560 (`crates/rt/src/opt.rs`
`Simp::folded_call`, `Simp::plain_data`, `Simp::data_size`).

## Verdict

**Merge.** I found no way for the fold to change a result, an output, an
effect, an error or the point where a program fails or loops. The work it
does at compile time is bounded. Hashes don't change. Two optional
one-line follow-ups are below (a defensive guard and a test input); neither
blocks the merge. I did not recount scan and expressions (see "Not done").

## Why it is safe

The fold replaces a call only when the simplified body of the new constant
is one of these:

- a literal or `Erased`;
- a load of a constant global with no parameters;
- a constructor for which `note_constant` recorded `consts[made]`. That
  needs `closed(body)`, and `closed` accepts only values (`Global`, `Lit`,
  `Erased`, `DoneK`, and `Ctor`, `PartialApp` or `Closure` of values). No
  `Prim`, `Call`, `Let`, `Match` or request can be inside it.

So what replaces a call is always a value that the simplifier derived from
the call. Nothing is left to run, and so nothing can fail, loop or perform
an effect where the call did not. Anything that is still a computation
leaves the constant not closed. The fold then gives up, empties the
constant to `Erased` and clears its `consts`/`aliases` entries, so pruning
drops it. A constant built from a closure or a partial application is
still the value the call returns. `data_size` counts such a node as 1.

### Q1: effects, crashes, non-termination, work bounds

- **Effects.** A `{Fail}` call that succeeds folds to its computation
  value. In probe `fail2.sw`, `firstOf [0, 0, 7]` became the constant
  `Probe.firstOf.%34`, run with `%EffectTranslate` as before. A call that
  fails (`firstOf [0, 0]`) holds a `%stop` request around a primitive. It
  is not closed, so it stays a call. Output on main and on the lane,
  machine and native: `before / at 3 / at 2 / error: empty list`, exit 1.
  IO bodies contain `%print` and never fold (`say.sw`: three `say [1, 2]`
  lines on both binaries).
- **Crashes.** Of the primitives, the simplifier folds only `Nat`
  add/mul/sub/leq/eq, `Int` add/sub/mul/neg/comparisons, and `TextLength`
  (`Simp::fold`). None of these can fail. `divFuel`, array access and
  every other primitive stay as `Prim` nodes, so a body that uses one is
  not closed. The language is total, so a pure primitive has no failure
  to hide anyway.
- **Dead code.** `let_with` drops a `let` that nothing reads. This rule is
  older than this change, and the fold inherits it. In a total language it
  can't remove a failure or a loop: `Partial` recursion is a request, not a
  pure call.
- **Non-termination.** Probe `spin2.sw`: `spin 5 [1, 2]` (`{Partial}`,
  same arguments) sits behind a runtime test inside a loop. Main and the
  lane both print `before / at 3 / at 2 / at 1` and then loop, the same on
  both; I stopped both by PID. A total function can't recurse on the same
  arguments, since the termination checker refuses it.
- **Bounded work.** Each fold attempt simplifies one body with the usual
  `FUEL` (200). A nested fold sits behind `nested < EARLY_DEPTH` (8).
  Attempts are capped at `FOLDS_PER_FUNCTION` (32) per origin function,
  copies included. Results are memoised by key in `cx.copies`, so a repeat
  call reuses the earlier answer (`folded` or `None`) and costs no new
  attempt. In the worst case that is 32 bodies of simplification per
  function, each bounded as before.
- **Big numbers.** A bare `Nat` or `Int` literal argument is not a
  "known" shape. `specialise` keeps only constructor data, functions and
  dictionaries. So `tower 6 3`, with repeated `x^16` per level, is not
  folded: the IR still has `Probe.tower(3, 3)`. Literals inside
  constructor data do get the existing arithmetic folding (the 4 and 7 in
  the `a_lambda_capturing_variables` snapshot).
- **Not a regression, but worth a ticket.** The tower probe in a branch
  that never runs (`tower5.sw`, `tower6.sw`) takes 1.1 s for `tower 5 3`
  and **57 s** for `tower 6 3`, on main and on the lane alike (57.19 s and
  57.18 s, about 90 MB). Something earlier than this change (the
  elaborator's check or lowering) evaluates `3^(16^6)` at compile time,
  even though the run never does. See "Findings".

### Q2: is the folded value exactly the run-time value?

- **Sharing.** The value is a constant global, or a literal or a
  constructor without fields used directly. This is the same treatment as
  SW-7399's constant records: an immutable value read where the call's
  result was. Run-time values of these types are immutable, so sharing one
  can't be observed.
- **Arrays.** The IR has no array literal. `%ArrayFromList`, `%ArraySet`
  and the rest are `Prim` nodes, so an array is never closed data and can
  never be a folded value. Probe `arr2.sw` runs `(build [1, 2, 3]).toArray`
  and then `.set` in a loop. The list folded to `Probe.build.%25`, and
  every iteration builds a new array from it
  (`%ArrayFromList(Probe.build.%25)`). The output is the same on main and
  the lane, machine and native: each `set` is visible only in its own
  iteration, and the constant list stays `[10, 20, 30]`.
- **Erased.** `Erased` is accepted as data. Lowering puts it only where
  nothing reads the value, as before. In the `recursion_on_lists`
  snapshot, three `Main.total.%N = erased` constants are attempts that
  were given up and emptied. The snapshot is taken without pruning, and
  they are pruned in a real run.
- **Text.** `Lit::Text` and `Lit::Chars` are immutable. Text appends are
  not folded, so an interpolated text stays a call.

### Q3: the `plain_data` fallback

When the fold gives up, the call is specialised only on the arguments that
are not plain data: functions, dictionaries, and data larger than
`FOLD_SIZE`. The data arguments stay ordinary arguments of the call.
`copy_for` handles a subset of known arguments every time it runs with an
open argument, so this is its usual path. If every argument is plain data,
the call stays as it is (`functions.len() == known.len()` with no
functions), which is the same as main. If every argument is a function,
the result is `None`, also as on main. Before this change, an all-known
call got no copy at all. Now it gets a copy for its functions. That is
more specialisation than on main, and it is correct.

### Q4: is `FOLDS_PER_FUNCTION` deterministic?

Yes. `fold_tries`, `folded` and `copies` are only looked up and written,
never iterated. Attempts happen in the order the simplifier walks the
globals (a `Vec`) and their bodies. Keys are built from `{f:?}` of the
known shapes, which is deterministic. The IR doesn't enter the kernel
term, and the `hash_stability::` tests pass (below).

### Q5: snapshots, the step limit, and the row-dispatch test

- The three IR snapshots change as expected. Folded lists become chains of
  `const …%N` cells, and the fold unrolls `foldLeft` over them
  (`Std.List.foldLeft[empty][7](Nil, 9)` in the entry). Each new snapshot
  also gained an `assertion_line:` header line. That is insta noise, which
  appears when a snapshot is re-recorded. It is harmless, but it could be
  removed so the diff shows only the IR.
- `nat_shaped` 258 → 252 steps: fewer steps, because a call on a constant
  was folded. This is expected under D3447 (the output is unchanged; the
  test checks that the runners agree).
- `a_pure_use_of_map_has_no_row_dispatch`: its assertions (no `Empty`, no
  `bindIn`/`doneIn` anywhere in the IR) still hold and still mean
  something, because `Std.List.map[empty][cells]` is still in the
  unpruned IR. But main no longer calls the empty-row `map`: the literal
  `[1, 2, 3]` folds to a constant. The test therefore no longer shows "a
  pure use calls its empty-row variant". Suggested follow-up: give `map`
  a list the fold can't see, for example `List.range 3`, since a `Nat`
  argument is not a known shape. That means re-recording the snapshot,
  which needs a build, so I left it to a small follow-up rather than
  doing it in this paper lane.

### A gap in a comment (optional one-line guard)

The comment in `folded_call` says that a recursive call passing the same
arguments on "calls the constant; the body then isn't closed". If the
whole body simplified to that call, it would be `Expr::Global(id)`. That
*is* closed, has no parameters and is a `Constant`, so the `data` test
would accept it, and the call would become a constant that loads itself.
A terminating function can't produce this: a same-argument recursion
fails the termination check, and `Partial` recursion is a request. So the
case is unreachable from checked source today. A guard
`&& h.0 as usize != made` in the `Expr::Global(h)` arm (one line) would
make the comment true without relying on the termination checker.
Recommended as a fixup at merge or on a small ticket.

## Tests run

All in the lane's worktree at b741828560 with `STITCHWORT_TEST_THREADS=2
NEXTEST_TEST_THREADS=2 nice -n 19`, one at a time, through `task
test:one`. Load was 30-45, caused by other work.

| Filter | Result |
|---|---|
| `package(stitchwort-rt) & kind(lib)` | 92 passed |
| `package(stitchwort-rt) & binary(it) & !test(/every_example_lowers\|examples_agree\|aoc_agrees\|every_aoc_main_lowers\|every_example_project_lowers\|the_library_lowers_and_its_tests_agree/)` | 180 passed, 7 skipped |
| `package(stitchwort-driver) & binary(library) & test(/hash_stability::/)` | 21 passed |
| `package(stitchwort-native) & binary(it) & !test(/examples_agree\|aoc/)` | 132 passed, 19 skipped |

Probes (`fail`, `fail2`, `say`, `array`, `arr2`, `big`, `tower3`, `tower5`,
`tower6`, `spin2`) ran on main's binary (7d180c706f) and the lane's, with
`stitchwort run` and `run --native`. Every output and exit code matched.
For `arr2` and `fail2`, `STITCHWORT_DUMP_IR` confirmed that the fold
fired.

## Not done

- **The cli `running` `run::|copy_model` tests.** The lane ran them; I
  did not rerun them, because of the load and the time budget.
- **Q6, the scan and expressions recount** with two `build:base` builds.
  The machine's load was 30-45 from other work, and the lane's own
  three-run figures (scan −11.1%, expressions −2.8%, instructions) are
  internally consistent with the IR changes. A recount belongs with the
  verifier or Overmind if wanted.

## Findings to file

1. **Compile time evaluates an unused, huge `Nat` call** (pre-existing,
   not this lane). `tower 6 3`, a call in a branch the run never takes,
   costs 57 s at `stitchwort run` on main. Find which stage evaluates it
   (elaborator normalisation or lowering) and bound it. Repro:

   ```
   namespace Probe

   def tower: Nat -> Nat -> Nat
     | 0, x => x
     | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

   def loop (k: Nat) (acc: Nat): Nat := match k with
     | 0 => acc
     | Succ j => if k == 1000 then loop j (acc + (tower 6 3) % 7) else loop j (acc + 1)

   def main(): {IO} () := IO.print "${loop 5 0}"
   ```
2. **The optional guard** above, `h != made` in `folded_call`'s
   `Expr::Global` arm.
3. **Restore `a_pure_use_of_map_has_no_row_dispatch`'s intent** with an
   input the fold can't see.
4. **`data_size` counts a literal as one node** whatever its length (a
   4,096-character `Chars` or a big `Nat` inside folded data). This is
   bounded in practice by `CHARS_LITERAL_CAP` and by the depth and fuel
   limits. It is noted only in case `FOLD_SIZE` is later read as a
   bound on memory.
