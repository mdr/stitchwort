# Review: `if h: a ∧ b` decided with its operands as variables (SW-5160, SW-7539)

23 Dec 2026, Opus, independent review of `9c7ad91907` (SW-7539) and `1ebeb6d7b8`
(SW-5160). No builds: the lane's release binary against this morning's `main`, both
with the lane's std. Instruction counts, not times.

**Verdict: merge after fixes.** SW-7539 is sound and can go as it is. SW-5160 makes
programs that `main` accepts crash or be refused (finding 1), and misses its own
speed-up whenever the right side has a call on a variable (finding 2). Both look like
small fixes in `bind.rs`; I couldn't build them, so neither is tested.

`slow` below is `def slow (n: Nat): Nat := match n with | 0 => 3 | Succ m => slow m`.

## Findings

### 1. A dependent operand crashes the compiler (serious, must fix)

```
type Tag (n: Nat) = | MkTag (v: Nat)
def Tag.val [n: Nat] (t: Tag n): Nat := match t with | MkTag v => v
def Same (n: Nat) (x y: Tag n): Prop := x.val = y.val
def mk (n: Nat): Tag n := MkTag (n + 1)
def d (a b: Nat): Nat := if h: b = 1 ∧ Same (a + 2) (mk (a + 2)) (mk (a + 2)) then 1 else 0
```

`main`: checks. Lane: `E-INTERNAL`, "variable at level 3 read back with 3 in scope".
The same with `Same …` on the left, and with `slow a` or `slow 5` for `a + 2`.

With an independent operand between, `def Apart (n k: Nat) (x: Tag n): Prop := x.val = k`
and `if h: b = 1 ∧ Apart (slow 5) (slow 6) (mk (slow 5))`, `main` checks and the lane
gives a meaningless `E-TYPE-MISMATCH`: "expected `Nat`, but this has type `Unit → Nat`".

Cause: after binding an operand, `shape` continues with
`cod.apply(&g, cx.fresh_var(&dom))`. `fresh_var` is the variable at `cx.level()`, which
is by then the *next* one. **The bug is on `main` already** (`if h: Same (slow a) …`
without `∧` crashes there, and so does `if b = 1 ∧ Same …` without `h`); the lane brings
it to every named `∧`, `∨` and `↔`. Fix: apply `cod` to the variable just bound
(`cx.last_var()`), and for a `Delayed` one to that variable applied to `()`. Test both
programs, and the one without `∧`.

### 2. The gain is lost when the right side has a call on a variable (should fix)

| Condition | main | lane |
|---|---|---|
| `x ∈ [300 literals] ∧ x ≠ 3`, instructions to check | 14.5 G | 0.75 G |
| `x ∈ [300 literals] ∧ x % 50 ≠ 3` | 14.4 G | **13.8 G** |
| `x ≠ 2 ∧ x % 50 ∈ [300 literals]` | 46.5 G | **45.2 G** |
| `zeros 50000 = [] ∧ n = 3` | E-RESOURCE | checks |
| `zeros 50000 = [] ∧ n + 1 = 3`, or `slow n = n`, or `n % 7 = 3` | E-RESOURCE | **E-RESOURCE** |

The bound search is thrown away in each bold row. `in_place_only` is set, and
`keeps_binders(&decision)` is then true, I think always for a joined condition: it
refuses any `Term::Meta`, and a decision found by `instantiate` still has its *solved*
unknowns in it. (Inferred: these programs have no unsolved unknown and no `match` on an
operand.) So "put in place if stuck" never happened in anything I tried.

The same cause has a second effect. A stuck operand on the *left* stays bound, though
the commit says each is now put in place: `slow n = 3 ∧ zeros 5 = []` is stored as
`(%0 %1 %2 => …) (slow n) …`, where `main` has `slow n` in place.

Fix: substitute the solved unknowns in `decision` and `prop` before `keeps_binders`
looks (`zonk_keeping`), so that only a real unknown keeps the binders. It changes hashes
and which path real code takes, so rerun the checks in "Found sound" after it. The tests
missed this because none has a stuck operand on the right beside a costly one; the
example's `step` takes the fallback.

### 3. One proof that `main` accepts is refused (report to Matt or accept)

```
def g (a b: Nat): Nat := if h: a * 2 < b ∧ b ∈ [slow 2, slow a, 8] ∨ slow 4 = b then a else b
theorem gC ∀ (a b: Nat) (p: a * 2 < b) (q: b = 8): g a b = a := cases
```

`main`: checks. Lane: `E-MATCH-MOTIVE`. `cases` is already fragile here: twelve close
variants gave the same answer on both, ten of them the same refusal. In 168 random
conditions, each with four statements proved by `cases` or `byComputing`, none that
`main` proved was lost.
It is the risk the paper named (section 4), so it should be known rather than found
later. Try it again after fix 2, which puts `a * 2` back in place.

### 4. JavaScript now runs some operands it skipped (low)

`def Guard (n: Nat) (xs: List Nat): Prop := n = 1 ∧ (xs = [3] ∨ xs = [4])`, then
`if h: Guard n ([n].map (x => deep (x + k))) ∧ n = 0` with `n` 0 and a recursion too
deep for the stack: `main` prints 0, the lane overflows. Also under `¬(…) ∧ …`. The
operand is on the left, so it is bound strictly, but `Guard`'s own `∧` would have
skipped it. `main` does the same without the outer `∧`. Fix if wanted: treat operands of
a call of a user's definition as skippable.

Likewise `let w := deep (n + k)` then `if h: n = 7 ∧ w = 3`: `main` finishes, the lane
overflows. That is what the language says (a `let` is computed first), and `main`
overflows too on `if n = 7 then w else 0`, so I'd leave it.

On the machine (about 40 conditions) and in native code (6), nothing ran that `main`
skipped, and the lane sometimes runs an operand once where `main` ran it twice.

### 5. Run-time cost in loops (low)

Native `--optimize`, 1,000,000 rounds, instructions:

| Condition in the loop | main | lane |
|---|---|---|
| `x ∈ [59 literals] ∧ x ≠ 3`, or the other way round | 8,206 M | 1,389 M |
| `x ≠ 3 ∧ y ∈ [1, 3, 5] ∧ y ≠ 4`, `y` a `let` | 326 M | 192 M |
| `x ∈ [1, …, 10] ∧ x ≠ 3`; two lists of 3 | 253 M; 177 M | the same |
| `x * 2 < 60 ∧ x ≠ 3` | 101 M | **108 M** |
| `x ∈ [m % 7, 4] ∧ x ≠ 3`, `m` the loop's counter | 157 M | **291 M** |

- A literal list is a constant, not rebuilt, and no `() => …` closure is left in the
  optimised code I read.
- The last row: a list with a computed item is now built each round and searched, where
  `main` compared the items. `if h: x ∈ [m % 7, 4]` alone is decided that way on `main`.
- `x * 2` costs 7 instructions a round for staying bound; fix 2 should remove it.

### 6. Checking cost of long conditions (low)

80 conjuncts `slow (n + i) = x`: 1.7 G to 3.0 G. When nothing decides the condition,
both searches run in full, and an error on 40 conjuncts goes from 4.5 G to 12.2 G, on 80
from 27.7 G to 86.7 G. `main` is already superlinear there. No exponential growth: a
proposition that unfolds to 512 uses of one operand went from 6.4 G to 3.1 G.

## Found sound

- **`Bound::apply`**, by reading: innermost first, operand `i` shifted by `i`, the
  binders' types substituted along with the body, arguments applied in source order. A
  mix of kept and substituted operands is right, also for dependent types.
- **`in_place_only`** can't leave a skippable operand strictly bound: either all stuck
  operands go in place or the search is dropped.
- **`nodes == 1`** in `rename_in`: the count starts at 0 for each solution and goes up on
  entry, so it is 1 only for the whole value. An unfolding retried after `rename_call`
  fails is still that value.
- **SW-7539:** 32 statements (a lemma with and without implicit arguments, hypotheses,
  a list with a variable tail, false and stuck ones, `auto`, brackets, `let`, an argument
  of a function, a `Set`): the same on both, but for `byComputing`'s message, which now
  shows `2 ∈ [1, 2, 3]` rather than the chain of `∨`: better.
- **Conditions:** about 30 forms (under `match`, in lambdas, `let`s, effects, records,
  `Set` and `Map`, texts, a function parameter, opaque definitions, a user's instances,
  `if` and `match` as operands, chained comparisons): same result on both.
- **Goals:** 15 open goals after `rewrite` and `cases`: 14 the same, one better.
- **Real code**, 13 AoC days, `check --no-cache`, same output, 2 to 3% fewer instructions: 2020 days 1, 11, 12,
  17; 2021 day 13; 2024 days 7, 8, 13, 14, 15; 2025 days 4, 6, 8 (each with its
  proofs). No program there has a named condition with `∧`; most have an unnamed one.
- **Std.Parse:** the optimised IR of `scan-mechanical` and `expressions-plain` is
  identical. (Their executables ran 3 to 4% more instructions, which is the incremental
  build of the lane's runtime library, SW-2474, not this change.) **Std.Args:** one
  comparison is arranged differently; 3,000 arguments cost 0.5 to 0.9% more, within that
  same difference. Machine and JavaScript: no more than `main`.

## Is it worth it?

With fix 2, yes: the added code is modest, long lists beside another condition become
usable, and loops over them run 6 times faster. Without it, no: `x % 50` in place of `x`
loses the whole gain, which nobody could predict. If fix 2 turns out hard, the simpler
form is to delay every skippable operand, stuck or not, and drop `in_place_only` and the
fallback (untried; watch what goals show).

## Not checked

The fixes; the roguelike (its files share the namespace `Rogue`, so checking one is the
whole project); `Aoc.Year2026.Day09` (stopped after two minutes); unsolved
unknowns in a condition, beyond number literals; Std.Args on more than one program;
which node makes `keeps_binders` true, which I inferred.
