# Review of SW-7500 (a match before a decreasing call) and SW-7499 (the copy warning)

23 Dec 2026, Opus. Branch `lane/SW-7499` with main merged in (1d8dd59fc3),
against main at ae5c4f473e. Both compilers were built afresh with
`task build:base`.

## Verdicts

- **SW-7500: not yet.** It is correct in everything tried, but a loop with two
  matches before its recursive call and a known function argument gets slower:
  53% more steps and 20% more cycles (finding 1).
- **SW-7499: merge.** Its warnings agreed with the run-time copies in all ten
  programs. One claim made for it is wrong: it can change whether a program
  that states a cost bound checks (finding 3).

They are separate commits: 2ee22fc743 and f2b15f305b (SW-7499) don't need
a9a12faa1c (SW-7500).

## Findings

### 1. High (SW-7500): some loops take more steps than before

```
import Std (IO, List, Nat)
type Cave = { after: Nat → List (Nat, Nat), weigh: Nat → Nat → Nat }
def Cave.near (cave: Cave) (i: Nat): List (Nat, Nat) := cave.after i
def relax: (cave: Cave) → (f: Nat → Nat) → (edges: List (Nat, Nat)) → (cost total: Nat) → (Nat, Nat)
  | cave, f, [], cost, total => (f cost % 1009, total)
  | cave, f, [(i, w), ..rest], cost, total => relax cave f rest ((cost + cave.weigh w i) % 997) ((total + f w) % 991)
def walk (cave: Cave) (f: Nat → Nat) (cost total n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => cost
    | Succ k => match relax cave f (cave.near k) cost total with
      | (a, b) => match relax cave f (cave.near k) cost total with | (c, d) => walk cave f (a % 1000) (f d % 1000) k [decreasing := arithmetic]
def main(): {IO} () :=
  let a := List.length IO.args() + 2
  IO.print "${walk { after = i => [(i, a), (i + 4, 2)], weigh = x y => if y % 2 == 0 then y * a else x } (x => x + 2) 3 a (a + 6)}\n"
```

| Program | steps, before / after | cycles for 2 million rounds, G |
|---|---:|---:|
| above: two matches, plain list walk | 117 / 179 | 1.212 / 1.461 (+20.5%) |
| two matches, `relax` passing itself a new closure | 165 / 205 | 2.265 / 2.435 (+7.5%) |
| one match, plain list walk | 67 / 59 | 0.668 / 0.629 (-5.9%) |

The cycles are medians of three runs on a machine in use, not in a quiet
window; the instructions (8.30 to 9.92 G for the first) agree with them.

Before, `walk` stayed a self-recursive function, so it and `relax` were copied
for the known `x => x + 2`: `walk[3]`, `relax[4]`. Now the step's copy is
accepted, and the loop is a ring of four functions, `walk`, `%step[0]`,
`%match1[1]` and `%match2[2]`. The later copy of `%match2[2]` for the known
function is refused, so the whole ring keeps passing `f` along and applying it,
and `relax` with it. From the listings, the likely reason for that refusal is
that `walk` is still being simplified at that point, so the copy would have to
build the closure for it on each round; this wasn't traced.

In 280 generated programs the steps rose in three (188 to 236, 511 to 528, 212
to 216) and fell in 122. `Simp::specialise`'s comment says that no call costs
more steps than it did, which is no longer so. A fix should keep this program
at 117 steps or fewer, and carry it as a test.

### 2. Low (SW-7500): one generated program made more cells

147 to 150, with steps down from 666 to 639 (`gen.py`, seed 112). Not traced.
Frames and array copies never rose.

### 3. Medium (SW-7499): the verdicts reach `f.time`, so checking can change

The brief asks to confirm that only the warning depends on the analysis. It
doesn't hold: `consume.rs` says itself that verdicts drive the time charges,
and a theorem about `f.time` can start or stop checking.

- `go` as `pourDown` in `array-copy-decreasing.sw`, with
  `(probe.time (Array.replicate 1000 0) < 3000) = True`: refused by main (it
  charged 4,025), accepted now. No copy is made.
- `eachKey` with the array as the callback's second parameter, the callback
  reading the outer array, with `(probe.time (Array.replicate 1000 0) 4 < 900)
  = True`: accepted by main, refused now. The copy is real, and main charged
  nothing for it.

Both changes are corrections, and neither concerns soundness, but the commit
isn't "warnings only".

### 4. Low (SW-7500): a limit isn't always taken again

If the original gets simplified while its own copy is being simplified,
`simplified` already holds it, so the copy is compared with the limit taken
beforehand, from the original as written. That can only refuse a copy that
would now be accepted. Found by reading; no program was made for it.

## The questions on SW-7500

**Termination and depth.** Each function is simplified at most once: `early`
makes the drain skip it, and `simplified` stops a second early turn. A function
in progress is a placeholder constant, and `copy_for` returns before it looks at
the copies of one, so none is used half simplified. Early turns need a caller
that comes before its callee, so in practice a recursive group. In mutual groups
of 12, 40 and 100 functions they nested to depth 7 and no further.

A function simplified early at that depth can't make copies of its own inside,
and the drain won't return to it. That is a possible loss of speed; no program
showed it apart from finding 1.

**Growth and time.** One run each on a machine in use, check cache warm, machine
code compiled afresh. The instruction counts of the synthetic program were not
usable.

| Program | optimised listing, bytes | build, G instructions |
|---|---:|---:|
| tools/fmt, `Fmt.Twin.main` | 88,976,880, unchanged | 443.6 / 443.8 |
| roguelike, `Rogue.main` | 189,098, unchanged | 8.45 / 8.45 |
| 2026 day 9 (largest day by lines) | 433,954 / 485,615 (+11.9%) | 18.46 / 19.90 (+7.8%) |
| 2021 day 15 (dijkstra) | 221,742 / 227,005 (+2.4%) | 11.22 / 11.39 (+1.5%) |
| 1,000 such definitions | 838,512 / 872,630 (+4.1%) | 15.1 / 13.7 s of processor time |

Day 9 runs 0.4% fewer instructions for its extra code, the same cycles.
Copies are still held by 64 a function and the program-wide budget.

**Order and caches.** The result does depend on the order of functions, as it
did before; that order is the declarations', so it is fixed. Two fresh builds of
2026 day 9 were the same file, byte for byte. No cache needs a version bump: the
check and test caches are keyed by a hash of the source of the crates they
depend on, which includes `crates/rt`, and the native code cache by the code
generator's input and the build.

**Speed.** Quiet window, five alternating runs, median cycles.

| | cycles, G | change | instructions |
|---|---:|---:|---:|
| pidigits | 3.496 / 3.494 | -0.1% | +0.00% |
| binary-trees | 2.750 / 2.750 | +0.0% | -0.00% |
| memory-game | 3.918 / 3.796 | -3.1% | -0.01% |
| dijkstra | 1.404 / 1.296 | -7.7% | -7.31% |
| octopus | 1.239 / 1.240 | +0.1% | +0.00% |
| disk | 5.677 / 5.682 | +0.1% | -0.00% |
| expressions | 6.189 / 6.167 | -0.4% | -0.00% |
| scan | 2.658 / 2.655 | -0.1% | -0.00% |
| matcher | 3.161 / 3.161 | +0.0% | -0.00% |
| bridge | 3.819 / 3.821 | +0.0% | +0.00% |
| const-fold | 2.881 / 2.881 | -0.0% | -0.00% |
| rbmap | 3.804 / 3.807 | +0.1% | +0.00% |

bridge's 6.4% was noise. In every program but dijkstra the machine code is the
same before and after, apart from 12 bytes that load a build hash; so
memory-game's -3.1% is noise too.

**Steps, frames, cells, copies of arrays.** Counted on 288 programs: 160 with
`decreasing` loops, 120 with mutual groups, 8 by hand. All printed the same
before and after, natively and on the machine. The 8 by hand also stopped alike
at every step and frame limit, freeing every cell; the generated ones were not
run to every limit.

## Faults planted in SW-7500

The named tests are the seven in `lower.rs` on copies; the programs are 27 of
those above, and the mutual chains for faults 2 to 4.

| Fault | Caught by |
|---|---|
| The second comparison left out (every copy accepted) | `a_record_passed_on_is_not_rebuilt_in_a_loop`, `a_refused_closure_copy_keeps_the_copy_for_a_known_function` |
| The original simplified again by the drain | no test; one program's counts change (110 to 83 steps, so for the better) |
| The early turn not counted in `nested` | nothing; the copies inside still count, so the depth stays bounded |
| `busy` not put back | nothing changed in any program |
| Allowed in the run over handler twins too | nothing; no program tried reached it, 13 handler examples included |

No test was found that would fail for the last four without pinning a worse
result. A `debug_assert!` in `Cx::global` that a function isn't simplified twice
would catch the second. The author's test reads the listing and never runs the
program, so `matches_before_a_decreasing_call_agree_at_every_limit`
(`crates/native/tests/it/specialised.rs`) was added: one match and two, through
every step and frame limit. It passes, and catches none of these four.

## SW-7499

**It settles.** A group gets at most 8 rounds, then 8 more without constructor
paths, then counts as owning nothing, as before.

**Cost.** Not measurable: `Array/Array.sw` 2.79 / 2.77 s, `Array/Stride.sw`
2.86 / 2.89 s, `Graph/Search.sw` 5.98 / 6.14 s (least of three, processor time,
machine in use). A cold check of 2026 day 9 took 478.3 / 477.7 G instructions.
Nested `let`s and pairs 24 deep, and 1,000 `let`s in an arm, were no slower.

**Ten programs**, warnings against copies counted by `run --machine --profile`:

| Shape | copies | main warns | branch warns |
|---|---:|---|---|
| `decreasing`, a call's result passed on | 0 | yes, false | no |
| the same, the array read afterwards | 1 | yes | yes |
| a record's field handed to a callback | 0 | yes, false | no |
| the same, the record read afterwards | 3 | yes | yes |
| a pair from a `let` in an arm of an `if` | 0 | yes, false | no |
| the same, old and new both returned | 1 | yes | yes |
| the array as a callback's second parameter | 0 | no | no |
| the same, the outer array read in the callback | 1 | no, missed | yes |
| `decreasing`, two arrays swapped | 0 | yes, false | no |
| the same, old and new both kept | 4 | yes | yes |

## Not checked

- The gap the ticket leaves open: a copy written inside a `decreasing`
  definition's own body still gets no warning.
- Whether other files in std, AoC or the roguelike gain or lose warnings, apart
  from 2026 day 9 and 2021 day 15 (none before or after).
- Speed on x86, and the rest of the wide benchmark set.
