# Review of SW-7513 (natural fold steps copied with their loop)

23 Dec 2026, Opus. Branch `lane/SW-7513` with main merged in (dccd712c28),
against main at fcec6d40bb (its crates are those of f551edd9c7). Both compilers
were built afresh with `task build:base`. Six points were asked for; the
review was cut to three, so see "Not checked".

## Verdict

**Don't merge yet.** The results are right in every program tried, and most
natural folds gain a lot. But a fold ordered by a pair now uses two of
`List.foldLeft`'s 64 copies where one is kept, so in a program with 32 to 62
of them a later plain fold loses the copy it has on main: 66% more steps, 91%
more instructions, about 44% more cycles (finding 1).

## Findings

### 1. High: a later loop loses its copy, and takes more steps and frames

N definitions of this shape, each called once, then a plain fold:

```
def step [auto bOrd: Ord b] (f: a → b) (best: Option (a, b)) (x: a): Option (a, b) :=
  let score := f x
  match best with
    | None => Some (x, score)
    | Some (_, old) => match Ord.compare score old with
      | Less => Some (x, score)
      | _ => best
def once0 (xs: List Nat) (w: Nat): Nat := match xs.foldLeft None (step (p => (p * w % 2, p))) with
  | None => 0
  | Some (p, _) => p
-- once1 with % 3, and so on
def late (xs: List Nat) (w: Nat): Nat := xs.foldLeft 0 (acc x => (acc * w + x) % 1000003)
```

| N | main | branch |
|---|---|---|
| 5 to 30 | `late` copied | `late` copied |
| 35, 45, 55, 62 | `late` copied | **`late` applies a closure** |

At N = 35, the program whole: 12,578 to 20,840 steps with `late` run 400 times
over 24 elements, 5 to 6 frames. Natively, with `late` run 50,000 times over
1,000: 7.837 to 14.953 G instructions, 1.340 to 1.931 G cycles (one run, not in
a quiet window). N = 62 is the same.

The names show the cause: at N = 30 the listing keeps 31 copies of `foldLeft`,
but the last is numbered 61, where main's is numbered 30. Each such fold is copied for its function,
with the order open, and copied again for the order (the second `specialise`
in `Simp::call`, by reading); both count towards `COPIES_PER_FUNCTION`. With
`Nat` keys only one is made, and N = 62 keeps its copy. Main has the same cliff
at 64 copies; this moves it to about 32 such folds.

So "steps never higher" doesn't hold. A fix could give the first copy's place
back when the second replaces it, or make the second directly. Which real
programs have this many was not looked at, beyond the roguelike: its optimised
listing is the same size, with the same number of applies.

### 2. Medium: a constant inside an unread argument is no longer computed

`only_builds` takes `Expr::Global` for a plain read, but a constant is computed
when first read. A program can then pass a step limit it used to stop at,
which is the fault the author set out to rule out:

```
def slow (n: Nat): Nat := match n with | Zero => 1 | Succ m => slow m + 1
def table: Nat := slow 300
def ignore (unused: (Nat, Nat)) (n: Nat): Nat := match n with
  | Zero => 7
  | Succ m => ignore (m, n) m + 1
def main(): {IO} () :=
  let n := List.length IO.args() + 3
  IO.print "${ignore (table, n) n}\n"
```

Least step limit: 312 on main, 9 here. It is a wider form of what main does
already: `dead_params` drops a bare constant (`ignore table n` takes 9 steps on
both), and `let_with` drops a `let` nothing reads, whatever its value does.
So either exclude constants that aren't simple values, or
say in the comment that a constant's work may go; the comment is wrong now.

Of 420 generated programs, `slow` ran less often in 32. In 30 the difference is
the two constants'. The other two (`gen.py`, seeds 140 and 242) lose
direct calls of `slow` too, and in seed 140 an array `set` with them. The likely
reason is the `let` rule above, reached because more is inlined; not traced.

### 3. Low: a frame more where a constant's work moves

`bigconst` 3 to 4 frames, steps equal: the outer call no longer computes the
constant, so it is computed a call deeper. The same cause as finding 2.

## 1. Arguments that do work

`gen.py` makes folds and written-out loops whose steps have one to three
parameters they never read (or read in a rare arm), given calls, divisions and
remainders by zero, array `set`s and `replicate`s, constants, lists, closures
holding any of these; about a third of the steps perform an ability whose handler resumes
twice. An argument that itself performs an ability was not generated.

382 of 420 programs were swept (the rest were cut off by the time given):

| | up | down | same |
|---|---:|---:|---:|
| steps | 0 | 162 | 220 |
| frames | 0 | 101 | 281 |
| cells made | 0 | 168 | 214 |

Results are equal in all of them, and output in all 420. Native equalled the
machine whole, traced and at 12 step and frame limits each, with no leak.
Apart from constants and the two programs above, no argument's work was
dropped, going by how often `slow` ran; `set` and `replicate` were not counted.

## 2. Order and duplication

By reading: a record is taken out of a function value and bound before the
call, so it is built before the arguments to its left. Nothing it holds is run
twice, and it isn't moved under a lambda.

Three programs, results equal, steps never up: an ability performed in the step
and between calls, its handler resuming twice or stopping (sampled limits);
steps partly applied to costly values, shared by a list of steps and used under
a lambda (every limit); a record of functions with a costly field and a changed
array (every limit).

## 3. Going on for ever, and slower programs

Nothing ran away: a step that folds with itself at the order of pairs of its
own keys; two functions wrapping each other each round; a record whose function
is wrapped each round; mutual, nested and self-ordered folds. Each lists the
same number of functions as on main. `ever1` to `ever3` agree at every
limit.

Native, one run each, not in a quiet window (main / branch):

| Program | G instructions | G cycles |
|---|---:|---:|
| finding 1, N = 35 | 7.837 / 14.953 | 1.340 / 1.931 |
| finding 1, N = 25 | 7.837 / 7.837 | 1.344 / 1.216 |
| least and greatest by a key | 63.643 / 13.996 | 9.950 / 2.004 |
| counting into a map | 52.696 / 17.838 | 8.888 / 2.879 |
| a large key function | 79.363 / 32.045 | 13.575 / 5.891 |
| steps mapped over a list | 17.084 / 6.006 | 2.609 / 0.871 |
| an unread limit, a constant multiplier | 19.785 / 7.789 | 3.075 / 1.034 |
| tally in an array; nested folds; a function as accumulator | unchanged | unchanged |

## Not checked

- Cycles in a quiet window: the core ten, const-fold, rbmap, spectral-norm.
- Planted faults: none were planted.
- Growth and build cost on tools/fmt, 2026 day 9 and hundreds of folds; whether
  the rise in peak memory (1,319 to 1,382 MB) is real; whether tools/fmt loses
  copies as in finding 1.
- SW-7508 together with this, beyond the leak and native checks above.
- No test was added: those for findings 1 and 2 would fail on the branch, and
  belong with the fix.
- On the merged branch the 11 `lower` tests on copies pass. The native
  `specialised` tests were not run there.
- `determined_fields_are_rebuilt` was re-recorded after the merge. Against main
  it drops an unread size (`Nat.sub(v0, 1)`) and passes `erased` for two unread
  arguments, as the lane's version did.

# Second look: the mended rules (SW-7513)

23 Dec 2026, Opus. Branch at af1e89e69e, against main at fcec6d40bb. The
compiler was built from that commit with two switches added, one turning off
each of the two guards the lane left without a test.

## Verdict

**Merge.** Both findings of the first look are mended, and nothing tried gave
a wrong result. One small follow-up: finding A, a build that can take
exponential time on constants few would write.

## Findings

### A. Medium, unlikely: `only_builds` can take exponential time

It walks a constant's value through the constants that value reads, every time
it meets one. With `t1 := Node t0 t0`, `t2 := Node t1 t1` and so on, and
`(tN, n)` given to a parameter never read, the work doubles with each N:

| N | main, G instructions | branch |
|---|---:|---:|
| 21 | 0.42 | 0.64 |
| 24 | 0.45 | 2.27 |
| 27 | 0.42 | 14.9 (1.1 s) |

By that rate N = 34 takes minutes. Stopping after `FOLD_SIZE` nodes, as `plain_data` and
`data_size` do, mends it; the answer is then "keep it", which is safe.

### B. Low: one step more in one generated program

`lo.py` seed 359 takes 75 steps where main takes 74. A fold is reached by a
call where main has it in line. Not traced further. It is 1 of 400 new
programs, and 374 of them take fewer steps.

### C. Low: a comment undercounts

`give_back` says nothing calls the copy. A copy made from it can: if the body's
own recursive call passes something else, it calls the first copy, by the
`None` arm of `Simp::call`, which doesn't `take_again`. Found by reading. The
harm is one copy uncounted, within the "twice as many" the comment allows.

### D. Low: `expressions-mechanical` runs 1.6% more instructions

7.696 to 7.824 G instructions and 1.733 to 1.771 G cycles (+2.2%; medians of
three, not in a quiet window), on 2020 day 18's input 60 times over. The steps
are the same (70,090 on the input's first 40 lines), so the difference is
below them; not traced. `expressions` itself, in the core ten, is the lane's to
report.

## The guards

**`left_out` is needed, and now has a test.** Without it a program crashes:
`internal error: expected a Nat, got Erased`. `run c p xs := walk (i j => i +
c) dbl p xs 0`, where `walk` computes `p * 3 + 1` for a function that ignores
it. The copy for the closure reads no `p`, so it is left out. Eight loops deep,
at `EARLY_DEPTH`, `c` turns out to be 5; the rebuilt call then gets only the
copy for `dbl`, which does compute `p * 3 + 1`.
`specialised::a_call_is_not_rebuilt_from_an_argument_left_out` runs depths 7 to
10. It fails with that error when the second half of the guard (the parameters
kept) is off, and passes with it.

**The first half (captured values left out) is undecided.** Two families of
programs written for it, up to 11 loops deep, never reached it. By reading, a
recursive copy passes its captured values on, which counts as reading them, and
at that depth only a recursive function gets the partial copy. A refusal for
another reason could still lead there, so keep it.

**`copying` can't give a wrong answer.** It only decides whether a copy is
tried. Of 823 generated and hand-made programs none reached it. Of the programs
in `bench/compare` built from a `main.sw`, only `expressions-mechanical` did,
and there it earns its place: without it the executable is 50 kB larger, with
0.9% more instructions and about 2% more cycles (finding D's runs). No test was
added; one could count that program's functions.

## Giving a place back

By reading:

- **Twice?** No. `given_back` admits a copy once, and only a copy made by this
  same call is offered.
- **For one still called?** Only as in finding C. A later call that finds it in
  the cache either gets a copy of it again or takes the place back.
- **Without end?** No. A place given back is followed by a copy that counts, or
  is taken again. The one exception is a second copy found in the cache, and
  then the first copy is new, from a shape not seen before.
- **Worst growth.** A function can have 64 copies of each kind that count, and
  as many again given back: 128 and at most 256, where main has 64. Those not
  called are pruned. The size budget still holds for the ones that count.

Measured, with N folds ordered by a pair and then a plain loop:

| N | listing bytes, main / branch | build, G instructions | late loop copied, main / branch |
|---|---:|---:|---|
| 60 | 3,655 / 25,894 | 1.05 / 1.09 | yes / yes |
| 100 | 5,145 / 41,728 | 1.36 / 1.41 | no / yes |
| 130 | 43,305 / 64,192 | 1.62 / 1.69 | no / no |
| 200 | 132,345 / 157,152 | 2.21 / 2.30 | no / no |

So past 128 such folds the late loop loses its copy, as it does on main past 64.

## Constants that do work

Right in every case tried. The work is kept for a partial application of a
computed value, one of a constant that computes, a function after a `let`, a
constant that is another's name, a pair, a list or a record holding one, and a
division by zero; it is dropped only for plain data. A constant that performs
an ability (one resumed, one that stops, as a failure does) is performed
before the call, so the answers match main's. As on main, a bare unread
constant and an unread `let` are still dropped with their work.

## New programs

400 from a new generator, `lo.py`: folds, written-out loops and `decreasing`
loops given functions that ignore some arguments, through wrappers called with
constants. Output equals main's in all, on the machine. The earlier programs
rerun (24 and 48 by hand, 351 generated) agree too, none with more steps.

## Not checked

- Native code, frames, cells and limits on the 400 new programs: only output
  and steps on the machine. The new test compares native with the machine.
- Real programs' growth and all timings, which the lane measured.
- `Std.Fail` itself: a stopping ability of the program's own stood in for it.
