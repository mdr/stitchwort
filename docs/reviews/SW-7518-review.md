# SW-7518: lending copies, reviewed

Reviewed 23 Dec 2026 on `lane/SW-7518` at 9a2df52c20, against `main` at 450da9ecfe
(borrow-inference.md §13, `crates/rt/src/lend.rs`, `borrow.rs`).

**Verdict: mend finding 1, then merge.** Nothing found frees live memory, frees twice, leaks,
or changes a result, a step or a frame. But claim 4 of §13.3 ("nobody drops late", so peak
memory doesn't rise) is false, and a program can go from changing an array in place to
copying it at every step. A one-line change mended all three programs that showed it and kept
the gain.

## Findings

### 1. A value marked shared may have only one holder, and is lent (must fix)

`hands_over` refuses the copy for `Fresh` and `Own`, not for `Shared`. `Shared` means that
another reference was held when the register was filled, not that one is held at the call:

```
let state := p.state          -- Shared
let s := sizeOf p (n % 3)     -- p's last use: p is freed
match step (n % 2) state n    -- state has one holder, and goes to step[lend]
```

`main`'s `step` owns `state`, so it changes the array in it in place. `step[lend]` borrows it:
the array it takes out is counted, so has two holders, and `set` copies it. The value is then
dropped whole after the call. Each program has a cold caller that hands over.

| Program | main | branch |
|---|---:|---:|
| 20,000 turns over an array of 100,000 | 0.011 G cycles | 29 G (about 2,600 times) |
| a list of arrays converted cell by cell | 0.310 G, 507 MB | +143.8%, 1,008 MB |
| a list of numbers converted to another type | 0.157 G | +5.1% |

The turn is O(1) on `main` and O(size) here. `main` does the same if the cold caller is
taken out, since nothing then makes the parameter owned: the weakness is older, and this change
spreads it to programs that had escaped it.

Tried, not committed: `r & MOVE != 0 && owned(st)` in `hands_over`. The first two are back to
`main`'s instructions within 6% and to its memory, the third to +3.8% (dev builds), and the
lookup loop keeps its -37.4%. Not measured with it: the core ten. It also refuses a field of a value
that is still held, which gains by being lent; keeping those needs the register it was read from to be
live at the call. In 12 AoC days, 69 of 240 calls of a copy drop an operand just after,
so the cost of the plain mend should be measured.

Test: `borrow::a_field_whose_holder_is_gone_is_not_lent`, ignored because it fails (50 array
copies; 0 without lending copies, and 0 with the mend).

§13.3 claim 4 and point 3 of `lend.rs`'s soundness note need rewording either way. By reading only: `f x x`
with the first `x` lent and the second handed over also keeps `x` until `f` returns.

### 2. `f[lend]` reaches the user (small)

The array-copy note of an ordinary run, native or machine, says ``copied in `Main.step[lend]` ``, and so does
`--profile`'s array section. `[reuse]` does this on `main` already. `shared::source_name` drops
other marks; it could drop both.

### 3. The gain on the core ten is within what a rebuild moves (note)

The final build measures -0.23% instructions and -0.01% cycles on the core ten, not -0.33% and
-0.3%. `expressions` reads +0.3% and +1.2%, where the log has -0.6% and +0.1%. Its borrow flags are the same in both
builds; what differs is code of the runtime library, which contains `borrow.rs` and was compiled
differently. So 0.9% of instructions there says nothing about this change. The lookup loop, const-fold,
bridge and scan-mechanical gain in both builds.

### 4. The caps add up (note)

Lending copies may add 25% of the program after reuse copies have added their 25%.

## §13.3, claim by claim

1. *A function like any other*: holds. The copy is compiled, inferred, rewritten and checked alone.
2. *A caller follows the flags of the body it calls*: holds. Calls are renamed before flags are stored.
   Functions without parameters would be looked up under the wrong site, but lowering makes those constants.
3. *The inference ends, each call under its final choice*: holds. A caller's own flag that flips
   rescans it, so a call accepted while its operand was lent is judged again. A copy's
   flag that flips only makes fewer calls hand over.
4. *Nobody drops late*: false, finding 1. True of tail calls, where any owned value refuses.
5. *Cells reused*: holds.
6. *Handlers that resume twice*: holds in the programs run.

**"Unchanged" in bfe5ec01ae is exact.** A scan reads the body's flags, its refusals and its
callees' flags, and each change marks its readers. Checked by inferring twice, with and without
skipping, and comparing flags, reasons and refusals: equal for 64 small programs,
12 AoC days and the self-hosted formatter.

## Programs

- 210 generated with a new seed (751800) on the final code, through the author's sweep: all have a copy, all
  the same with and without copies, at about 16 step and 16 frame limits each, with no leak and
  the machine's allocation trace.
- 14 of mine, through the same sweep, all the same: handlers resuming never, once and twice; mutual
  recursion; one value lent to two parameters, and lent and handed over at once; arrays; loop
  records and a lending copy of the same function; `bump`'s reuse beside `find[lend]`; closures; failures caught
  by `Fail.toOption`; merges; stored subtrees; finding 1's shapes.
- `--optimize` (clang 21): 25 programs, the 14, the lookup loop and ten generated, print what the
  ordinary build does.
- Names: the depth note, `--profile` native and on the machine say `Main.find`, not the copy. Finding 2
  is the exception. The pc map, a developers' file, lists `Main.find` and `Main.find[lend]` as two bodies.

## Cycles

Final code built with `task build:base`, least of 5 in a quiet window at 07:06; `same` is the
baseline's executable built again.

| | cycles | instructions | `same`, cycles |
|---|---:|---:|---:|
| the lookup loop (p5b) | -14.5% | -37.4% | 0.0% |
| const-fold | -2.0% | -2.3% | 0.0% |
| disk | -1.1% | -0.1% | +0.4% |
| bridge | -1.0% | -1.6% | -0.1% |
| scan-mechanical | -1.0% | -0.6% | 0.0% |
| expressions | +1.2% | +0.3% | +0.2% |
| memory-game | +1.2% | 0.0% | +1.4% |
| dijkstra | +0.6% | 0.0% | +0.1% |
| 2021 day 15 | +0.4% | 0.0% | 0.0% |
| core ten | -0.01% | -0.23% | +0.16% |

Two earlier windows aren't used: a `dev` build was measured by mistake, and another
lane's test ran in it. Peak memory is within 1% but for finding 1.

## Faults planted

| Fault | Caught by |
|---|---|
| a function whose parameter became owned isn't scanned again | five `reuse::` tests |
| handing over is judged by the original's flags | four older tests |
| the calls of lambdas and the entry are looked up one body along | nothing; now `an_anonymous_function_that_hands_over_calls_the_original` (new) |
| a copy's frames aren't counted with its original's | nothing older; now `the_depth_note_counts_a_lending_copy_as_its_original` (new) |
| copies are kept though every call refuses them | nothing: only the program's size changes |
| a flip doesn't rescan the callers; a refusal doesn't rescan its body, or its lambda | nothing, and by reading nothing can: only the reason named in the dump may differ |

## Not checked

Compile cost; x86-64; the JavaScript backend beyond reading that no expression names a copy; bodies compiled in parts;
what `--count-bodies` reports; an uncaught failure in a copy, beyond the limits; whole AoC, the roguelike
or tools/fmt running; the mend of finding 1 on the core ten.
