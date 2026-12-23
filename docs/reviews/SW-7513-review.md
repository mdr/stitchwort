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
