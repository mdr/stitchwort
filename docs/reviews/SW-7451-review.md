# Review of SW-7451: plain matches keep their goal as written

Opus, 22 Dec 2026, 23:07. Branch `lane/SW-7451`; the code is `31a84e6a5f`,
the tests `90f583ab65`. Measured on the lane's binary of 22:35 (newer than
its last source edit, 22:29) and the main checkout's of 21:34, `--no-cache`,
with equations and with `STITCHWORT_NO_EQUATIONS=1`. Machine lightly loaded
(5-minute load 6 to 8), not quiet.

## Verdict

**Merge after fixes.** The change is sound and does what the ticket asks
(`g` and `h` of the repro: 350 ms of elaboration each to 5 ms). But a call
that costs between 20,000 and 2 million steps used to be computed once, at
the split, and is now computed again by each tactic step in the arm. That
refuses a program `main` accepts (F1) and makes others 20 to 60 times
slower (F2). F1 must be fixed before merging (D3688).

| Probe | `main` | branch |
|---|---|---|
| r4, `cases then arithmetic`, `sumTo 117000` | checked, 6.7 M steps, 0.35 s | **refused**, `E-ARITHMETIC`, 79.8 M steps |
| r4 with a `Nat` match | checked, 6.7 M | **refused**, 81.8 M |
| r4 with `sumTo 60000` | checked, 3.8 M, 0.2 s | checked, 43.6 M, 2.0 s |
| r2, 30 rewrites in each of two arms, `sumTo 90000` | checked, 4.6 M, 0.22 s | checked, 188 M, 8.7 s |
| r2 with `rewrite repeatedly [g] then h` | checked, 7.9 M, 0.37 s | checked, 468 M, 21.5 s |
| r2 under `STITCHWORT_WORK_LIMIT=100000000` | checked | **`E-RESOURCE`** |
| r5, 30 rewrites, `tower 5 5 % 7` | checked, 0.42 s | checked, 14.6 s |
| 60 arms `n h => h`, goal `∀ n => n < V → n < sumTo 90000` | 93 M steps, 76 ms elaborating | 184 M, 4.2 s elaborating |

Equations on or off gives the same verdicts, and the same steps for these.

## F1 (blocks): a program `main` accepts is refused

At the default limits, with and without equations:

```
namespace Probe

import Std (Nat)

def sumTo: Nat -> Nat
  | 0 => 0
  | Succ n => Succ n + sumTo n

type Tag = | Red | Green | Blue

def Tag.num: Tag -> Nat
  | Red => 0
  | Green => 1
  | Blue => 2

theorem t (b: Bool): ∀ (s t u: Tag) (n: Nat) => n < 5 → n + s.num * n + t.num * n + u.num * n < sumTo 117000 := match b with
  | True => cases then arithmetic
  | False => cases then arithmetic
```

`main` checks it. The branch reports `E-ARITHMETIC` in both arms:
"`arithmetic` can't prove `1 ≤ 0`", in the case where the goal is `False`.
Without the `match`, both binaries refuse it with the same error, at about
the same steps an arm (39.9 M). So the arm has lost what the split gave it:
a goal whose `sumTo 117000` was already a number.

The likely cause, from the steps and the code, not traced: `cases` has 20 M
steps a try (`cases.rs` `STEPS`), `sumTo 117000` takes about 2 M, and the
search computes it again after each attempt it takes back. A kept unfolding
is used only within its epoch (`value.rs`, `Kept::fits`), and the epoch
moves each time solutions are taken back (`state/metas.rs:383`). A goal
under a binder also makes a new call each time its closure is applied. So
sharing the value between arms doesn't make "computed once" true.

**Fix.** Keep `main`'s step allowance for the first folded read and cut only
the big-number work: `READ_STEPS` (2 M) steps, with the words of
`FIRST_READ_STEPS`. `tower 5 5 % 7` takes few steps, so it is the words that
stop it, and it would still stay as written. A call that costs steps would
be computed at the split, as on `main`. This should undo F1 and the
`sumTo` rows of F2, and F3's display. I have not built it. Add r4 as a test.

## F2 (high): the call is computed again at each step of an arm's proof

r2 is

```
theorem t (b: Bool) (holds: Nat -> Nat -> Prop) (f: Nat -> Nat) (g: ∀ (x: Nat) => f (Succ x) = f x) (h: holds (f 0) 4050045000): holds (f 30) (sumTo 90000) := match b with
  | True => rewrite g 29, g 28, …, g 0 then h
  | False => rewrite g 29, g 28, …, g 0 then h
```

and r5 is the same with `tower 5 5 % 7` for `sumTo 90000` and
`h: ∀ (k: Nat) => holds (f 0) k`. The cost grows with rewrites times arms.
From r2's 94 M steps an arm, a little over a hundred such arms would pass
the default 10 billion (projected, not run).

F1's fix doesn't help r5, which is the ticket's own number: its time is in
big-number work, which the steps don't bound. `main` is as slow outside a
`match` (one such chain: 7.3 s on both), so this is an old weakness that the
split used to hide. The lasting fix is to let an unfolding that read no
metavariable solution survive an epoch. If that is not done in this lane, r5
is a known slowdown to accept knowingly, with a ticket.

## F3 (medium): displays

- **An open goal can lose its text.** For

  ```
  def use2 (b: Bool): Big (sumTo 60000 % 10) := match b with
    | True => ?
    | False => mk 1
  ```

  `main` shows `⊢ Big (1800030000 % 10)` and the branch `⊢ …`. The same at
  80,000, 90,000 and 100,000; at 120,000 `main` shows `…` too, so the flaw is
  old and its range is wider. At 45,000 the branch is better: the call, then
  "computes to". `value_for_goal` (`pretty.rs:841-851`) answers `…` on any
  error, where it could fall back to `quote_as_written_shown` as it does on
  `None`. Which limit it meets I did not trace (frames, I suspect).
- **A note is lost.** A failing `rewrite Nat.addComm` with
  `sumTo 100000 % 5000049994` in the goal no longer says "the proof checks
  without this rewrite: … drop the `rewrite`".

## F4 (medium): the sharing has no test, and its comment says too much

`90f583ab65` removed `a_goal_every_arm_needs_is_computed_once_by_the_elaborator`,
the only test that the arms share one goal. Put it back, or say why not. The
doc of `branch_goal` (`lib.rs`) says a call one arm computes "is computed
once, not once a branch": true for a closed goal with nothing taken back
(60 arms of `cases` or `arithmetic`: 93.4 M and 93.6 M steps on both), false
under a binder or after a rollback (the last table row, and r2).

The new test, 300 matches with a 30 s limit, is a time test: the lane says
over 60 s without the fix. I did not run it.

## The questions

1. **Convertible, scoped, no leaks: yes.** `branch_goal` reads the goal at
   `cx.level()` and evaluates it in `cx.env`, as each arm did, and either
   term it may get is a term for the goal. It runs after the `unpin` calls
   and before any arm binds a field. `leave_branch` puts the context back
   before the next arm, so the environment is the one each arm evaluated in
   before. An arm's refinement makes a new value (`refine_in`, `check.rs`);
   the shared one is only read. What can change in it is a call's kept
   unfolding, guarded by epoch and modes (`Kept::fits`), so a solution taken
   back can't stay. A solution that is kept was visible to later arms on
   `main` too. An error ends the split, as `quote_folded`'s did.
2. **`quote_folded_if_cheap` leaves nothing but steps and finished
   unfoldings.** The two notes are put back, and the read solves nothing. At
   most 20,000 steps are charged before the turns. The choice does depend on
   what is already unfolded in the value, and it does reach stored terms:
   the theorem in the last section elaborates to a different term on the two
   binaries. I found no dependence on order: the same term with
   `STITCHWORT_JOBS` 1 and 4, and for three other theorems whether or not
   earlier declarations had forced the same call. A declaration's goal
   normally comes from its own signature, which is why. That is an argument
   and a few probes, not a proof. A warm cache was not tried. The
   20,000-step threshold makes the choice matter for far more goals than
   2 M did; F1's fix takes most of that back.
3. **The equations test is right.** A `Nat` holds no type, and `Comp`,
   `CompIn`, `CompD` and `Delay` anywhere in the type turn the shortcut off,
   so a skipped type can't compute to a computation. A "no" goes to the old
   read-back, so it is harmless. It misses calls returning anything but a
   bare `Nat` (`Bool`, `Text`, `List Nat`, an alias), which still compute.
4. **Tactics.** 43 small files, most with five shapes of match (`Bool`,
   `Nat`, two scrutinees, a dependent goal, a call on the matched variable),
   over `arithmetic`, `algebra`, `byComputing`, `byDecision`, `byFacts`,
   `cases`, `rewrite`, `rewrite repeatedly`, `match` on the call, and goals
   that must compute to a type. No verdict differs at three costs of the
   call; at the lowest most goals are probably folded as before. What
   differs is the cost, F1 and F2.
5. **Messages:** F3.
6. **Comments and tests:** F4. The rest of the comments match the code.

## The term that differs

```
def pos (n: Nat): Bool := match n with
  | 0 => False
  | Succ k => True

theorem useT (b: Bool) (n: Nat) (f: Nat -> Nat) (e: f 6 = n): f (sumTo 60000 % 1800029994) = n := match b with
  | True => match h: pos n with
    | True => rewrite e then byComputing
    | False => e
  | False => rewrite <- e then byComputing
```

`dev term --full --raw` gives different terms on `main` and the branch. So
hashes can move, and the verifier should run all three hash snapshots.

## For Matt

Nothing if F1 is fixed. Merging with F1 open would be a narrowing, and his
to decide (D3688). Leaving r5's slowdown is a trade he may want to know of.

## Not checked

- Either proposed fix, any cargo build, any test, clippy, hash snapshots.
- std, AoC, the roguelike or `tools/fmt` on the branch.
- A warm cache; how the terms compare after the merge of `main`, which
  brought in no code.
- The projected refusal at the default step limit in F2.
