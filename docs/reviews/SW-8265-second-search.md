# Review: `byFacts`' second search (SW-8265)

24 December 2026, of 5c685c0fca, 60d3d1ac59 and 7ea96c8883, by an agent that didn't
write them. Baseline: the compiler of the merge base's code (`lane-8265/base54`).

## Verdict: merge after one fix

An accepted program is refused, because the second search also runs for `byFacts then t`.
The fix is one condition in `second_search` (`crates/elab/src/facts.rs`):

```rust
let more = call.body.is_none() && (failed.could_wait || !case_facts(cx).is_empty());
```

I built that and tried it (not committed): both refused programs check again, the time
that doubled below is flat, and `facts-case-equation.sw` and `facts-premise-waits.sw`
still check. No `.sw` file in `examples`, the library, `aoc`, `tools/fmt` or `games`
writes `byFacts then t`, except two examples whose `t` is `?`. `docs/syntax.md` should
then say that the second search is only for a `byFacts` without `then`.

If `byFacts then t` should have the second search as well, hold it back while
`Decl::plain_bool_ifs` is set and in a `match`'s first try of its arms, and allow it in
their last. That is more code, and the doubling needs its own cure.

## The break

[SW-8265/Data.sw.txt](SW-8265/Data.sw.txt) is the whole program. The definition is data:

```
def pick … (rule: ∀ (new: Loan) => free new.book = True → saved new → low < high)
    (yes: c x = True → low < high) (no: c x = False → low < high) …: Marked low high :=
  if c x then { n = 1, ok = byFacts then arithmetic } else { n = 2, ok = byFacts then arithmetic }
```

- **Before:** a plain `if` on a `Bool` gives its branches no fact of the test.
  `arithmetic` failed there with `E-ARITHMETIC`, one of the codes `wants_test_fact`
  (`check/checking.rs`) takes to mean "check this again as a `match` that has the
  fact". So `pick` became a `match`.
- **Now:** `rule`'s first premise waits, the second search closes the branch at the first
  try, and `pick` stays an `if`. Its kernel term, and so its hash, is different.
- **Refused:** `pick … = { n = 1, ok = yes h }`, proved by `rewrite repeatedly [pick, h]`,
  is now `E-UNSOLVED`. In a second program, `rewrite repeatedly [pick] then byComputing`
  now makes 500 rewrites and stops with `E-REWRITE-REPEATEDLY-BUDGET`.

Of 119 generated theorems about `pick` and a twin of it (7 statements, 17 proofs each),
those two are refused only by the new compiler, and 31 are accepted only by it. The new
term is the better one, but the change promises to move nothing that was accepted.

A `match` moves the same way: with arms `byFacts then (yes x byComputing)`,
`with_hidden_equation` (`matching.rs`) used to name the equation and now doesn't. The
term changed; none of the same 119 theorems, restated for it, was newly refused.

Without `then`, the error is `E-FACTS`, which `wants_test_fact` doesn't list, and the
`arithmetic` that `byFacts` tries by itself doesn't note that an equation is wanted. So
the fix closes both routes.

## 1. Who acts on a failure

I listed every function in `crates/elab/src` that takes a snapshot, or calls `attempt`,
`transaction`, `within_try`, `pure_first` or `settle_retried`, and read those that could
hold a `byFacts`.

| Place | Finding |
|---|---|
| plain `if` on a `Bool`, then as a `match` | **breaks**, above; not in the author's list |
| `match` arms, then with the hidden equation | the term moves, above |
| `cases`, also inside another's `then` | held back: an inner last try runs only in an outer last try |
| `rewrite repeatedly`'s rules | safe: `check_rule` elaborates each rule first and passes its error on, so a rule whose `byFacts` fails is refused, never skipped |
| guards (`check_proof_if`) | only for proofs, whose terms nothing computes with |
| waiting tactics (`tactic_or_wait`) | safe: no second search where the goal holds an unknown |
| `if` as a line, dot calls, computed calls, late number literals | read, not probed: a difference needs the two ways to give `byFacts` different goals |

**Comparing run.** Output and exit code, both compilers:

- The 229 examples that mention `byFacts` or `cases`: eight differ, all expected (the two
  new accept examples, the five budget messages, the new goal example).
- The 27 theorems that hold a `byFacts` in `aoc` (15), `tools/fmt` (6) and the roguelike
  (6): each checks with both, and the term given to the kernel is the same. I compared
  terms because `stitchwort hash` checks the whole project.
- The library: I compared the two hash listings the author left (24,546 lines). They are
  identical. They come from an earlier build of the branch (21:04), before the last edits
  to messages and goals; I didn't run the hashes again.

## 2. Unknowns

No break found. The caller's unknown in a hypothesis isn't solved: the second search is
undone and the call fails as before. When two facts could settle the waiting premise,
the further one is reached. A premise that only a rule proves, once its value is known,
is proved. `solved_since` is read before anything is kept, and a failure restores the
snapshot.

One small thing, which the first search does too: with `byFacts [rule _]` where nothing
settles the `_`, the call succeeds and the declaration fails later with `E-UNSOLVED`.
Where the premises need the second search this used to be `E-FACTS`. Both refuse.

## 3. Steps and time

- **Independent of what ran before:** `Budget::attempt` starts fresh counters, and its
  steps aren't taken from the declaration's. Stack is the declaration's own, as for
  every other attempt.
- **It multiplies in `byFacts then (byFacts then …)`:** each level checks its `t` in both
  searches. The 4 million doesn't bound it, since each inner search has its own. CPU
  seconds for a failing proof:

| Nested `byFacts then` | Before | Now | With the fix |
|---|---|---|---|
| 10 | 0.07 | 0.19 | 0.06 |
| 12 | 0.07 | 0.58 | not run |
| 14 | 0.08 | 2.13 | not run |
| 16 | 0.07 | 8.14 | 0.07 |

- **Nested `cases x then (cases y then …)`** has a roughly constant cost: failing at depths 7,
  8 and 9 took 0.16, 0.27 and 0.52 s before, and 0.76, 1.69 and 2.44 s now. The author's
  23 s to 47 s is the extra last try. Only failing proofs pay it.
- **Big numbers aren't counted by steps:** a case equation holding a tower of powers took
  3.3 s before and 5.5 s now. `by_known_value` also limits big-number words
  (`CHEAP_WORDS`); the second search could do the same. Not needed for the merge.

## 4. Messages

- **`E-CASES-BUDGET`:** the new advice is clear where the splits are calls. In
  `cases-budget` and `cases-budget-int` every split is a variable, so there is nothing to
  name with `let found := …`, and the note is now three choices long. Better: give that
  choice only when a split was on a call.
- **`cases found then ?`** on a call's result lists `_: find n = Some value✝`, but not
  `value✝` itself, so a name appears that the listing never introduces. `_: p n` for the
  true case reads well.
- **`docs/syntax.md`** says the listing shows `_: p n = False`; its example shows the
  first case, `_: p n`.
