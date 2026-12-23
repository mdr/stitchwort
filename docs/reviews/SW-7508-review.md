# Review of SW-7508: cells kept for later calls, fewer reuse copies

Opus, 23 Dec 2026. Branch `lane/SW-7508` with `main` at ea4cef091b merged in
(64f310d41a).

**Verdict: safe to merge.** I found no way to write over live memory, free a
cell twice or leak one, and none that changes a result, a step or a frame. Two
kinds of loop get slower, by 26% and 16% of cycles in my programs (findings 1
and 2). Neither affects correctness; finding 1 comes from this change's own rule
and should be mended soon.

## Findings

### Medium

1. **A cell is kept for a call that seldom runs, and the call that always runs
   goes without.** `spare` (`crates/rt/src/code.rs`) counts a later `if` or
   `match` as needing as many cells as its hungriest branch. So one rare branch
   with a call that could fill the cell keeps it from the call before the
   branch, and on every other turn the cell is freed unused:

   ```
   | Succ n, sum, MkAcc t c =>
     let next := tally (c % 2) t c              -- main: fills the cell
     if n % 1024 == 0 then loop n (sum + total next) (flush 1 t c)
     else loop n (sum + c % 2) next             -- now: the cell is freed here
   ```

   30 million turns: 1.874 to 2.375 G cycles, **+26.7%**. The same shape with a
   tree node and a rare `rebuild`: 1.674 to 2.102 G, **+25.6%**. A constructor in
   the rare branch already did this on `main`; the change extends it to calls.
   Worth trying: keep a cell from a call only if every branch to come can use it
   (`min`, not `max`, over branches). `balance (insert x l) k r` isn't affected,
   since both calls are in the same branch. Not tried.

2. **A function that loses its copy can lose its borrowed parameter for every
   caller.** `find` walks a tree and has more exits that miss than that build
   its result, so it gets no copy now. One cold caller gives it the tree at the
   tree's last use. On `main` that caller went to `find[reuse]`, and the hot loop
   could go on lending; now both call `find`, which takes the tree as its own and
   counts references at every node. 3 million lookups: 1.617 to 1.881 G cycles,
   **+16.3%** (instructions +58%). The author names the cause for 2025 day 9
   (one caller decides the lending for all) but not that rule 2 now exposes it
   elsewhere. The mend belongs in `borrow.rs`: a copy that owns, or lending
   decided by caller.

### Low

3. **Peak memory rises by one empty cell a frame in deep recursion that isn't a
   tail call:** 757.5 to 860.1 MB (+13.5%) at 800,000 frames, 190.8 to 216.4 at
   200,000. It is 128 bytes a frame for a cell of four fields, so it is bounded by
   the stack: at most the cells one body takes apart, for each frame. The fields
   have been moved out, so nothing else is held.
4. **"More than half of its exits" depends on how the source is written.** Exits
   are instructions, each counted once: arms that return separately count one
   each, arms that join before the return count one between them, and a default
   arm that the match compiler repeats counts each time. So `add` below keeps
   its copy because its last arm is repeated. The count has no notion of which
   exit is hot. It is well defined, but not something to explain to a user.
5. **The exits are counted with a wider set of copies than is made.** `uses`
   plans with every function that can fill a cell (`filling`), then drops some; a
   cell kept in that plan for a dropped function goes elsewhere in the real code.
   This can only make the choice of copies slightly wrong.

## The questions

1. **One token to its end.** `claim_for_call` and `Expr::Ctor` take the token out
   of `tokens`, so it has one taker on each path; `branch` and each match arm
   restore the list. A call moves it, a constructor empties it, and a path that
   does neither drops it with the frame, as do errors and limits. A resumption
   holds values, never a native frame, so resuming twice can't hold one twice.
   - *Offered twice (the author's fault):* harmless, and now caught. The first
     taker is given the register with `MOVE`, which empties it on the machine;
     natively `known` marks it `Empty`, and refuses to compile a copy's call
     that isn't a move. So the second taker always gets `Erased` and makes a new
     cell. What it costs is reuse: the dead token hides a full one.
     `a_cell_passed_on_is_not_offered_again` counts that.
2. **Sizes.** A copy is looked up by the token's size, and native code refuses a
   mismatch when it compiles (fault F7). My random programs have a type with
   constructors of two, three and four fields.
3. **Interplay.** Borrowing: a copy's token is fixed as owned (`Fixed::Last`), and
   a lent cell kept for reuse is an assertion. Loop records: a loop's own turn
   still takes only the token it was entered with (`own`), and `takes` leaves
   such calls out of what is kept. TRMC loops get no copies, as before. Arrays
   and shared cells: in the random programs.
4. **The count.** `settle` finds the least fixed point of a rule that only grows
   as more functions are found, so the order of functions can't change it, and
   nothing iterates over a hash map. A function with two exits, one filling, is
   exactly half and gets no copy. Losing a copy alone didn't cost cycles: with
   cells of eight fields and a hot exit in the minority it was 16% faster.
5. **Peak memory:** finding 3.
6. **Compile time.** Two more planning runs for each function and size wanted. On
   chains of 1,000 and 4,000 functions, in both source orders, lowering took 17
   and 71 ms (17.6 and 58 to 60 on `main`), and the whole build was within 0.3% of
   instructions: no worse than linear there. I didn't repeat the formatter's
   +4.8%. No cache version is needed: the build fingerprint covers `crates/rt`.

## Random programs

220 programs (three recursive data types and a record with an array, rebuilds,
early exits, calls down and round, a handler that resumes twice or never); 213
check. Against `main`'s compiler, on the 212 compared: the same output, steps and frames in all (194
finish; the others stop at a limit of 60,000 steps or 2,000 frames, for which only
the output and the error are compared). Within the new compiler, the machine,
native code and native code with traced counts agree, also at seven step limits
and five frame limits for each program that finishes, and native code leaks
nothing. Three allocation traces differ between machine and native, all in
programs that run out of steps; the same three differ on `main`.

New cells rise 0.7% over all of them (449,836 to 452,854), and by up to 26% in one.
59 programs have copies, against 135.

## Cycles

One quiet window, least of five runs, both compilers built fresh by
`dev/build-base`. Output the same in every pair.

| Program | `main` G | branch G | change |
|---|---:|---:|---:|
| rate: a rare `flush` after `tally` (finding 1) | 1.874 | 2.375 | **+26.7%** |
| rare: a rare `rebuild` of a node (finding 1) | 1.674 | 2.102 | **+25.6%** |
| lend: lookups, one cold owner (finding 2) | 1.617 | 1.881 | **+16.3%** |
| lend, the cold caller inlined | 1.870 | 1.875 | +0.3% |
| relax: two exits | 1.876 | 1.875 | -0.1% |
| expire: a trie with many misses | 1.918 | 1.910 | -0.4% |
| deep: recursion, not a tail call | 0.373 | 0.369 | -1.1% |
| const-fold | 0.658 | 0.651 | -1.1% |
| sim: a rare `cool` of the result | 1.693 | 1.667 | -1.5% |
| split: a tree with rare tilts | 0.862 | 0.838 | -2.8% |
| vm: most exits stop | 1.824 | 1.749 | -4.1% |
| rbmap | 3.810 | 3.650 | -4.2% |
| wide: cells of eight fields | 0.166 | 0.140 | -15.7% |
| simplify: smart constructors | 0.424 | 0.310 | -26.9% |

rbmap and const-fold agree with the author's -4.6% and -1.4%.

## Planted faults

F1 is the author's; the rest are mine. Run against the `reuse::`, `loop_records::`,
`code::` and `tokens::` tests, each undone after. "New" marks a test I added.

| Fault | Caught by |
|---|---|
| F1 a token passed on is still offered | `a_cell_passed_on_is_not_offered_again` and two more, all new |
| F2 a branch leaves its tokens to the next | 12 tests |
| F3 a loop that only passes a cell round gets a copy | nothing; now `a_loop_that_only_passes_a_cell_round_gets_no_copy` (new) |
| F4 a branch's cell is thought to reach what follows it | two of the older tests |
| F5 an `if` needs the sum of its branches' cells, not the larger | nothing; now `a_condition_may_use_a_cell_its_branches_dont_need` (new) |
| F6 a token is passed without `MOVE` | native code refuses to compile it: most of the tests |
| F7 a copy of any size will do | the same: `copies_given_no_cell_build_a_new_one` |
| F8 later uses aren't capped by the cells held | nothing; now `each_later_call_has_a_cell_kept_for_it` (new) |

F3, F5 and F8 can't change a result, a step or a frame: they alter only which call
is given a cell, or which copies exist, and each cell given is still moved once, to
a taker of its size. So their tests count cells and copies.

## Not checked

x86-64; `--optimize`; large projects (tools/fmt, the roguelike, AoC) and the rest of
the core ten; the runtime's own cells (`cells.rs`) by a program aimed at them; peak
memory beyond the table's programs and the deep one; whether `min` mends finding 1
without losing the gains.
