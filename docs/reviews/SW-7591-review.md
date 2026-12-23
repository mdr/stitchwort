# SW-7591 review: values built in the branches that read them

Independent review of `crates/rt/src/sink.rs` on `lane/SW-7591` (`11bf41d260`
against `0d4f7de7b6`), 23 Dec 2026. Read-only on code; every program below was
run with both compilers on four routes (`run`, `run --machine`,
`build --native`, `build --native --optimize`).

**Verdict: merge.** No wrong result found. Two follow-ups are worth tickets
(findings 1 and 2); neither needs to block.

## Findings

### 1. A constructor that would have reused a cell is dearer after the move (low, performance)

The builder's reading of octopus is right, and it is worse than "a cell
carried through a test": in this shape the move loses even when the value is
never read. Octopus's hot loop (`Std.List.map[empty][2][24][43][cells]`) takes
a `Pair` apart and built `%mk(v1, v7)`, two fields, straight after; now it
builds it in the `else` arm. A probe of the same shape:

```
namespace Probe
import Std (Fail, IO, List, Nat)
def weigh (p: (Nat, Nat)): Nat → Nat
  | Zero => p.fst + p.snd
  | Succ n => weigh p n
def go (m r acc: Nat): List (Nat, Nat) → Nat
  | [] => acc
  | [(c, e), ..rest] =>
    let at := (r, c)
    if e % m == 0 then go m r (acc + 1) rest else go m r ((acc + weigh at 0) % 1000003) rest
def build (acc: List (Nat, Nat)): Nat → List (Nat, Nat)
  | Zero => acc
  | Succ n => build [(n, n + 1), ..acc] n
def rounds (m acc: Nat): Nat → Nat
  | Zero => acc
  | Succ k => rounds m (go m k acc (build [] 1000)) k
def main(): {IO, Fail} () := match IO.args() with
  | [text, every] =>
    let n := Fail.need text.toNat "n"
    let m := Fail.need every.toNat "m"
    IO.print "${rounds m 0 n}"
  | _ => Fail.fail "usage: N M"
```

Instructions retired (`/usr/bin/time -l`, native `--optimize`, `20000 M`, 20
million turns; the never-read row repeated three times, within 0.03%):

| The pair is read | Before | After | |
|---|---:|---:|---:|
| always (`M` = 1000000) | 9,105,513,099 | 9,184,077,622 | +0.86% |
| half the turns (`M` = 2) | 8,565,434,655 | 8,625,030,791 | +0.70% |
| never (`M` = 1) | 8,026,823,141 | 8,066,201,217 | +0.49% |

So where the value would be built in a cell the same arm has just emptied,
building it early was nearly free and moving it costs 2 to 4 instructions a
turn, whichever arm runs. (Why the never-read case loses I did not trace to
the machine code; the reuse pass says native code checks a token at compile
time only "where it can follow the token from where it was made".)

A small rule is available: don't move a `Ctor` of `n` fields whose `let` sits,
through `let`s only, in a `Match` arm of a data constructor with `n` runtime
fields. It needs the arm's type (`program.types`), about 15 lines. It is an
approximation of what `crate::code` decides (whether the scrutinee is unique
is only known at run time, and another constructor may take the token first),
so it duplicates a little of that knowledge. The log's wins are untouched by
it: their values sit in `Nat` arms, which empty no cell. I could not try it
(read-only). My view: worth a ticket and a measurement, not a condition of
merging; the loss is under 1% in a loop that does nothing else.

### 2. Cubic time on a long chain of `let`s (low, compile time)

`arms_to_sink_to` calls `reads(body, x)` at every `let` it passes, and `walk`
does that for every allocating `let`, whether or not anything moves. Lowering
time for one generated function (`build --machine --timings`):

| Program | `let`s after lowering | Before | After |
|---|---:|---:|---:|
| 90 four-item lists, read in one arm | 360 | 3.7 ms | 49 ms |
| 180 such | 720 | 9.0 ms | 358 ms |
| 120 such, all read after, no branch (nothing moves) | 480 | 6.5 ms | 172 ms |

Doubling the chain costs 7.3 times. `MAX_NESTING` caps it: a chain of 300
lists (1,200 `let`s) is skipped and lowers in 19 ms, so the worst is about a
second or two per function just under the cap (extrapolated, not run). The
generator (`chain` and `flat`, arguments above):

```
def f (a b: Nat): Nat :=
  let x0 := [a, b, 0, a]
  …
  if a == 3 then use x0 1 + use x1 1 + … else b      -- chain
  use x0 1 + use x0 2 + use x1 1 + …                 -- flat
```

Fix: in the `Let` case test `reads(value, x)` first and, when it is 0, go on
into the body without scanning it (if the body doesn't read `x` either, the
answer is `None` anyway); scan the body only when the value reads `x`. That is
one scan of each body per `let`, quadratic at worst.

`within` skipping bodies over `MAX_NESTING` is right: `walk`, `reads` and
`place` all recurse, and the optimiser skips the same bodies.

### 3. A hole is reached only in the arm that reads it (note; same as the optimiser already does)

`trivial` counts `Expr::Global`, and a constant is evaluated at its first
read, so a moved value can move that. With `def missing: Nat := ?` and

```
def f (i: Nat): Nat → Nat
  | Zero => i
  | Succ rest =>
    let held := [missing, i]
    if i == 50 then f (use held 1) rest else f (i + 1) rest
```

`f 0 10` stopped with `E-UNREACHABLE` before the change, as `run --reference`
does, and prints `10` after it, on all four routes. The optimiser before this
lane already does the same when it takes a value apart (`let n := if i == 50
then held.length else 1` printed `10` with the old compiler), so this is not
a new kind of difference. The module doc's "It moves no call, so code that
may run forever is safe with it" should say that a constant's first read can
move.

## Checked and found sound

- **Slots.** `Checker::bind` refuses a slot bound again while in scope, so
  everything bound between the `let` and the arm, and the arm's fields,
  differs from `x` and from what the value reads; the doc's argument holds.
  A `let` inside another `let`'s value is already ordinary IR (`let v4 = { if
  { let v4 = … } … }` before the change), and the copies in sibling arms have
  the same value, so a pass that kept facts by slot would still agree.
- **The value is never placed anywhere new in kind.** Only at the head of an
  arm of `If`, `Match` or `NumSwitch` reached through `let`s; never as a
  `let`'s value directly, never into a call's argument or a lambda. `%tick()`
  and twin calls stay where `effects_in_place` wants them.
- **Closures.** A closure copied to two arms names one lambda twice. `prune` and
  `dead_params` (which erases a capture at every site of the lambda) go by
  lambda id, not by site; `trmc` was not read for this.
- **Results**, same before and after on all four routes: records and closures
  around an array with the array read, changed or passed on between the `let`
  and the branch, in arms that read the value and arms that don't (eight
  loops, the pass fired in six); prints, `Fail` and `State` between the `let`
  and the branch, `Match` arms that bind, values that are another `let`'s
  value (five functions; the pass fired in four places, among them the closure
  "what to do after the print" and one inside a lambda's body); `Partial`
  recursion (the pass did not fire there).
- **Copies.** The machine profile's array copies are the same before and
  after in every program: 4,004 and 4,004 in the eight array loops (2,000
  each in the two that change the array while the record holds it, which copy
  either way), 102 and 102 in the `Partial` one. The claim that no array
  gains a holder stood up.
- **Code size.** An `If` has one reading arm when the value moves, so `If`s
  alone move and never copy. Copies need a `Match` or `NumSwitch` with two
  reading arms and one other, and a source `match` after a `let` is lifted to
  a helper (`f.%match1`), which the value is passed to: a 60-item list read
  in 23 of 24 arms, and in 3 of 4, did not move at all. So growth is bounded
  by a value's size times its reading arms and comes mostly from handler
  twins, as the log's 0.7% for matcher says.

## Not checked

- No random program generator: five handwritten programs and four generated
  shapes. No whole benchmark, AoC or test run (rules).
- The reuse rule of finding 1 was not built or measured. The octopus figure
  itself was not re-measured; the probe above stands in for it.
- `sums`, `slots`, `lend`, `borrow` and native code were exercised through
  the programs, not read.
- Step, frame and memory limits: an allocation now happens later, so a run
  that hits a limit can stop after a print it used to stop before. Not tried.
- The worst case of finding 2 just under the nesting cap, and wide values.

## Tests

The unit tests build `If` and `NumSwitch` only. A mistake none would catch:

- `Match`: dropping the test of the scrutinee, or placing the value outside
  the arm's fields; no unit test has a `Match` or an arm that binds.
- `apply` not visiting lambdas' bodies, or visiting constants.
- The `MAX_NESTING` guard removed.
- A `PartialApp` value (only closures and constructors are built in tests).
- Nothing measures time or size, so finding 2 passes every test.

## Comments and names

Clear on the whole; the module doc is the best account of the pass. `within`
says little (it is the nesting guard); `part` is fine beside `allocates`. The
"Nothing is held longer" paragraph is accurate. The last sentence of the
module doc needs the correction in finding 3. The log's "Left" could add that
a value is not followed through a one-arm `Match` (a field read), where it
stops today.
