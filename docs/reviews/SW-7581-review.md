# SW-7581 review: a catch inside `State` code compiled to a match

Independent review (Opus) of `lane/SW-7581`, 23 Dec 2026, about 55 minutes.
No code was changed. Compilers compared: `base-57e701cd11` (before) and
`base-919cadd20b` (after); the only later change under `crates/rt` is a unit
test in `handlers.rs`.

## Verdict

**Merge.** I found no wrong answer, no crash and no program that got slower
or unreasonably slow to build. The four findings are low or for information;
none needs a change before merging.

## Findings

1. **Low: the fourth nested catch loses everything, and the log doesn't say
   so.** A loop with `k` catches inside one another on each step, under
   `State` (native `--optimize`, instructions a step):

   | Catches | Before | After |
   |---:|---:|---:|
   | 1 | 18,336 | 489 |
   | 2 | 42,618 | 557 |
   | 3 | 58,403 | 623 |
   | 4 | 74,358 | 74,360 |

   At four the loop has no called twin. As I read it, the innermost catch is
   a residual fold past `MAX_CATCHES`, the loop then starts more folds than
   it answers operations, and `losing` drops its twin, so the outer three go
   back to the runtime too. It is no worse than before,
   and the answers agree. Worth a sentence in the performance log.
   Reproducer: `loop m ((acc + v) % 10007)` with
   `v := num (Fail.toResult (() => num (Fail.toResult (… work m))))`,
   four deep, run by a pure `def total (n: Nat) := State.run 0 (() => loop n 0)`.
2. **Low: memory on deep recursion rises natively too; the log gives only the
   machine.** `climb` (a `modify`, an `ensure`, then `1 + climb m`) under one
   catch inside `State`, peak memory:

   | Depth | Native before | Native after | Machine before | Machine after |
   |---:|---:|---:|---:|---:|
   | 99,000 | 4 MB | 54 MB | 86 MB | 35 MB |
   | 400,000 | 18 MB | 210 MB | 109 MB | 255 MB |
   | 1,500,000 | 87 MB | 781 MB | 175 MB | 1,391 MB |
   | 3,000,000 | 186 MB | 1,559 MB | 269 MB | stops, 1,567 MB |

   About 520 bytes a level, so the native limit of 16 million levels would
   need about 8 GB (extrapolated, not run).
3. **Low: `caught` traps where the runtime falls back.** If a fold's table had
   rules that miss an operation, `effect.rs`'s `renamed` hands it to the
   generated forward, where the new code reaches `Unreachable` (`renaming`'s
   empty case). It can't happen today (below), but the two rely on that
   differently. A comment at `forward_rules` saying the rules must cover the
   row would keep a later change to `clauses.rs`'s `rules` honest.
4. **Information: `State.run` written straight inside `IO` code can miss the
   gain.** `IO.print "${State.run 0 (() => loop …)}"` in `main` stays on the
   runtime (29,983 before, 29,986 after, one catch); moved to a pure
   function it takes 489. The report says "its row may hold an operation
   that can be resumed", which is the design's stage 4. Measurements and
   tests of this pass should go through a pure function.

Found on the way, in both compilers, so not this change: a body with eight
catches nested through `let`s (`seqg.py 8 nest`) didn't finish building in
60 s at 88 MB. I didn't find which phase it is in. Worth a ticket.

## The builder's weak points

1. **`forward_rules` when the table misses an operation: can't happen.** The
   rules come only from `clauses.rs`'s `rules`, over six mappings. `sigId`,
   `sigLeft` and `sigRight` give one rule that matches everything; `sigCase`
   puts both sides of the `Plus` in; `sigCompose` drops a pair only when
   neither side is a prefix of the other, and covers its row if its parts do.
   Only `sigFromNo` gives none, and its row has no operations. Any other
   mapping gives no rules, and then `passes_on` must accept the code.
   `maps::compose` and `under_catch` keep the cover by the same argument.
2. **`passes_on`: nothing else matches.** It needs the same operation slot, and
   the handler's own `k` either as it is or in a lambda that is exactly
   `y => k y`. A changed argument, answer or order fails one of those. It
   skips `let`s it doesn't read, which is safe as the IR is pure. A clause
   for a forwarded operation isn't something the source can write. A handler
   that carries a state gives a function there, not a `Call`, and is
   declined. A skipped clause of the catch's own ability mentions `k`, so it
   is declined too.
3. **The wider `movable`: sound.** The `let` is kept whenever the translated
   body still mentions the slot, so a call that isn't read as a computation
   stays where it was. Tried: a program built by an expensive function and
   used under a lambda 300 times, in one branch of two, after a `put`, and
   picked by an `if`; `{Partial}` code that quits; a `?` after a failure
   (not reached) and one that is reached (same error).
4. **`View` equality: sound.** A row holds an ability once (`E-DUPLICATE`), so
   two types of one ability meet only by nesting; types are erased and
   operations are told apart by their `L`s and `R`s, which the key has.
   `Halt Nat` and `Halt (Option Nat)` nested both ways, with the inner clause
   raising the outer one's operation, agree on every route.
5. **Lambda ids across rounds: sound.** The program's lambda list isn't changed
   until the last round, and the views and their lambdas are carried
   together, so `program.lambdas.len() + i` names the same lambda each time.

## The two judgements

- **Depth: accept.** The message is right on the machine and natively
  (`run` and a built program, with `STITCHWORT_NATIVE_FRAMES=50000`): "it
  recursed more deeply than allowed ... deepest in `Main.climb`".
  JavaScript finishes 3 million, as it doesn't run this pass. 50,000, 99,000,
  400,000 and 1.5 million deep finish on every route tried, so I found no
  ordinary program that now stops.
- **Code growth: accept.** Nothing became unreasonable:

  | Program | Build before | Build after | Executable |
  |---|---:|---:|---:|
  | 20 catches in a row in one function, `--optimize` | 1.54 s | 1.58 s | 1% smaller |
  | Random, 853 lines, 11 functions | 4.05, 4.15 s | 4.06, 4.19 s | 9% larger |
  | Random, 694 lines, 11 functions | 1.80, 1.80 s | 1.76, 1.89 s | 6% smaller |
  | Random, `r0060`, `--optimize` | 2.74 s | 4.04 s | 25% larger |

  The last is one run each on a busy machine. The size the pass reports for
  the program's own code rose 2 to 3.5 times on some random programs (5,866
  to 20,338 nodes on `r0044`) with the executable the same size to 0.1%.

## What was run

- `stitchwort-rt::it lower::the_library_s_determined_fields`: passed, 33.7 s.
- Random programs of a new shape (`gen.py`): 224 valid programs (9 more didn't
  type-check), one at a time. 222 agreed on every route. `r0083` was marked
  different only because my script compared a "still checking" note; its
  native output is the same. `r0210` computes for about 48 s on the old
  compiler and ran past my time limits on the machine with both compilers
  (60 s; the new one 100 s too), so its machine answer is unconfirmed as
  written; with its recursions started one level deep, both compilers give
  the same output on `run` and the machine.
  Each has two to five recursive functions over random rows, in random order,
  of `State`, a program's own state, `Fail`, two abilities that never resume,
  one with a parametric answer and one that mixes both kinds. In them:
  catches up to four deep, catches written for one row whose clauses use the
  state, fail or call on, handlers that resume once, twice or never, lists
  of functions, and handlers outside in random order. The answer expected is
  the old compiler's with handler removal off; compared with it are the new
  compiler's `run`, `run --machine` and native code (every other one
  `--optimize`), JavaScript on every fifth or tenth, and removal off on the
  first 15. In 9 of 11 looked at, the new pass gave code of a different size.
- By hand, each on the old compiler with the pass on and off and the new one's
  `run`, `--machine`, native and `--js`, all agreeing: one ability at two
  types (`a1`); five catches with a reversed row, whose clauses use the
  state, fail and rethrow (`a2`); an array in the state (`e1`, "array copies:
  none"); `{Partial}` (`e2`); holes (`e3`, native not compared); computations
  moved to their use (`m1`); failing functions and guards from a list and
  records (`s1`, `s1p`; no twin was called there, so they test the fallback).
- Speed: loops with a resuming handler inside or outside the catch are
  unchanged (44,767 to 44,776 and 46,490 to 46,496 a step); a list of failing
  functions under a catch goes from 12,081 to 675.

The programs are in
`/private/tmp/claude-550/s/318779087158/scratchpad/review-7581` (`t/`, `r/`),
which is scratch.

## Not checked

- The branch's own new tests in `handler_direct.rs` and its unit test: read,
  not run.
- Arrays in the state only in `e1`'s two shapes; `IO` in the row only through
  `main`.
- The step limit, a frame near the native limit of 16 million, and the
  builder's performance figures.
