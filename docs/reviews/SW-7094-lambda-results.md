# SW-7094 review: what a lambda's result relies on

Opus review of `lane/SW-7094` (ef059e582), 16 Dec 2026, against `main`
at 6c9ceb4df. The change: `returns_unshared` (a bool) becomes
`lambda_result`, which reports what a lambda's result relies on. Each of
the lambda's parameters relies on what the callee hands it (`passed_to`).
A `busy` list breaks cycles such as foldLeft's accumulator, and
`Own::Fails` carries the real reason.

Probes were run with the lane's release binary (and `main`'s, for
comparison) using `check`, which gives the warning and the `.time` value,
and `run --machine --profile`, which gives the machine's copies. The
files are in the lane's scratch folder, and each program is reproduced
below.

## Verdict

**Merge after fixes.** The lane fixes what it set out to fix (F2 of the
SW-7087 review). It also fixes a one-step record rotation that `main`
undercharges, and nothing I tried is worse than on `main`. But the cycle
guard's soundness argument doesn't hold once paths change along the
cycle, and I have a program that is still undercharged (B1 below). That
hole is on `main` too, so it isn't a regression. The doc comment claims
it is closed, though, and the fix is local to this lane's code. Fix it
here, or at least correct the comment and file the gap. S1 (hands lose
positions) is SW-7093's class, but SW-7093's planned guard does not
close it.

## Blocking

### B1. The busy guard drops needs when the path changes along the cycle

`consume.rs:1896` (`Source::Result(k2) if busy.contains(k2) => {}`) and
its doc at `consume.rs:1866-1871`.

The argument is: "what one of them hands back relies on nothing beyond
what its result is already found to rely on there". That holds only when
the busy callback's result is needed at the same position as the one
the outer `lambda_result` is being judged at. But `lambda_result` is
judged at `path`, while its parameter is read at whatever path the body
reads it at. If the body moves a value from one field to another, the
fixed point needs the callback's result at *other* paths. Skipping it
loses whatever reaches the asked-for field only after two or more steps.

As equations, for a fold `fold xs acc f`, its result at `p` is
`start@p ∪ R@p`, with `R@p = body(start ∪ R)@p`. Take a rotation,
`{ a = t.b, b = t.c, c = t.a }`. Then `R@a = start@b ∪ R@b`,
`R@b = start@c ∪ R@c` and `R@c = start@a ∪ R@a`, so the full answer at
`.a` is `start@{a,b,c}`. The guard computes `start@a` (from the fold's
own `Param(acc)` source) together with `start@b`. It never reaches
`start@c`. A 2-field swap happens to escape, because the outer
`Param(acc)` source supplies the other field.

```
namespace Probe
import Std (Array, Nat, List)

type Trio = { a: Array Nat, b: Array Nat, c: Array Nat }

def hundred: Array Nat := Array.replicate (count := 100) 0

def fold (xs: List Nat) (acc: Trio) (f: Trio → Nat → Trio): Trio := match xs with
  | [] => acc
  | [x, ..rest] => fold rest (f acc x) f

-- After two steps `a` holds what started in `c`.
def growRotated (array: Array Nat): Nat :=
  ((fold [1, 2] { a = Array.replicate 3 0, b = Array.replicate 3 0, c = array } (t _ => { a = t.b, b = t.c, c = t.a })).a.push 1).size

def keepRotated (array: Array Nat): Nat := growRotated array + array.size

-- One step: `a` holds what started in `b` (the control).
def growRotatedB (array: Array Nat): Nat :=
  ((fold [1] { a = Array.replicate 3 0, b = array, c = Array.replicate 3 0 } (t _ => { a = t.b, b = t.c, c = t.a })).a.push 1).size

def keepRotatedB (array: Array Nat): Nat := growRotatedB array + array.size
```

Measured:

| | lane | main | machine |
|---|---|---|---|
| `keepRotated.time hundred` | 24, no warning | 24 | 1 copy, 100 elements (`run --machine --profile`) |
| `keepRotatedB.time hundred` | 121, warns | 20 | copies |

So `keepRotated` is an undercharge: the verdict and `f.time` say the
push is in place, but the machine copies. This is the failure that
`a_time_that_charges_no_copy_makes_none_on_the_machine` exists to catch.

The fix is to run the cyclic callback to a fixed point rather than skip
it. With the busy set, compute the callback's result at the whole value
(`path = []`) with the cyclic sources skipped (R₀). Then recompute with
each cyclic parameter relying on its non-cyclic sources ∪ Rₙ, until Rₙ
stops growing. The lattice is finite: roots are the caller's parameters,
`Result(q)` and `Part`, and placements are capped at `MAX_PLACE`, past
which a root becomes `Part`. Finally, judge the body at `path` with the
parameters at the fixed point. Cap the rounds, as the group fixed point
does (`for _ in 0..8`), and answer `UnknownCallback` at the cap. On the
rotation this settles in 3 rounds, with `.a` relying on `array`.
`keepFirstOf` (`acc _ => acc`) settles in one round with nothing added,
so the lane's in-place results stay.

A cheaper sound fallback is to treat a busy hit as `UnknownCallback`
unless the lambda's body returns each parameter whole or not at all.
That would still give `acc _ => acc` and `_ x => x` but refuse
rotations. I'd do the iteration, which is about 20 lines in
`lambda_result`.

Either way, add `keepRotated` (and `keepRotatedB`, which the lane now
gets right while `main` doesn't) to `cost_audit.rs`'s `LAST_USE` and to
the machine cases.

## Should fix

### S1. A hands list drops where in the handed value the source sits, so a lambda parameter's roots are mispositioned

`sources_of` (`consume.rs:2476`) maps a `Placed { at, root }` to a
`Source` and ignores `at`. `passed_to` (`consume.rs:1874`) then judges
the caller's argument at `[]` and takes its placements as the
parameter's. If the callee hands over `{ inner = p, .. }`, the
parameter's roots sit one field too high. A path into the parameter then
meets them `Apart`, and they are dropped: no root at all, so nothing is
refused.

This is F1 of the SW-7087 review (SW-7093), but this lane extends it from
changes inside a lambda to lambda *results*. SW-7093's planned guard
does **not** cover this shape: it refuses a path that runs into an
`Array` or a missing constructor, but here no path reaches the argument,
because `follow` returns nothing.

```
namespace Probe
import Std (Array, Nat, List)

type Two = { x: Array Nat, y: Array Nat }
type Box = { inner: Two, tag: Nat }

def hundred: Array Nat := Array.replicate (count := 100) 0

def boxed (p: Two) (f: Box → Array Nat): Array Nat := f { inner = p, tag = 0 }

def growBoxed (array: Array Nat): Nat :=
  ((boxed { x = Array.replicate 3 0, y = array } (b => b.inner.y)).push 1).size

def keepBoxed (array: Array Nat): Nat := growBoxed array + array.size

-- The same through a change inside the lambda (callback_param, on main).
def boxedN (p: Two) (f: Box → Nat): Nat := f { inner = p, tag = 0 }

def growInLambda (array: Array Nat): Nat :=
  boxedN { x = Array.replicate 3 0, y = array } (b => (b.inner.y.push 1).size)

def keepInLambda (array: Array Nat): Nat := growInLambda array + array.size
```

Here `keepBoxed.time hundred` and `keepInLambda.time hundred` are both
13, with no warning, on both the lane and `main`. The machine makes 2
copies of 100 elements. To see why, follow `b.inner.y`: it is
`[Field 0, Field 1]`, while the parameter's root sits at `[Field 1]`
(the argument's `y`, rather than `inner.y`), so `meet` gives `Apart`.

The fix is the one the SW-7087 review called precise: keep `at` in the
hands list (`Hands` holding `(Vec<Step>, Source)`), and have `passed_to`
and `handed` place each source's roots at it (`place(at, …)`), while
`handed` follows the path through it (`meet`). That also closes
SW-7093's shapes without needing a type walk. I'd widen SW-7093 to this,
or file it as a sibling. It doesn't need to block this lane, since
`main` is the same.

### S2. The doc of `passed_to` and `lambda_result` states the guard as sound

The doc is at `consume.rs:1866-1871` and `2008-2016`. Until B1 is fixed,
say what the guard assumes: that the busy callback's result is needed
at the same position. Also, `lambda_result`'s doc links the parameters
to `Self::callback_param` and says "`busy` is as for `callback_param`".
The parameter and the link now belong to `passed_to`.

## Nits

- **N1.** `callback_param` (`consume.rs:1860-1864`) now runs `passed_to`
  before checking `self.owning`, so the `NotOwned` reason wins over an
  `UnknownCallback` that used to win. This changes only the message,
  never the cost, and the lane reports 47 examples identical. Test
  `!self.owning` first to skip the work as well.
- **N2.** `examples/accept/array-copy-lambda-returns-param.sw:5-7` has a
  broken reflow ("A lambda returning / a new array returns / something
  fresh"). Rewrap it.
- **N3.** `lambdas(t)` (`consume.rs:962`) counts every nested lambda,
  not the callback's arity. Extra parameters fail (`hands` has no entry,
  so `Fails(UnknownCallback)`), so this is safe. A one-line comment in
  `lambda_result` would save the next reader the check.

## Questions answered

1. **The cycle guard.** It is unsound when the path changes along the
   cycle: B1, with the 3-field rotation as the failing program. A 2-field
   swap and same-path cycles (`acc _ => acc`, foldLeft's element) are
   covered, the swap only by the outer `Param(acc)` source. Wrapping the
   accumulator in a constructor each step can't change the type for a
   fold, so the rotation (fields or list positions) is the shape to pin.
2. **Other ways to undercharge.**
   - A parameter the callee hands at a position below the argument: S1,
     with its failing program.
   - Shapes that are fine, all charged in probes:
     - a lambda capturing an outer array (`_ => array`: "a lambda
       captures it");
     - a nested HOF (`apply array (x => apply x (y => y))`: 109);
     - a callback applied twice (`twice array (x => x)`: 108);
     - a lambda bound by `let` or stored in a record: a `Var` that isn't
       a function parameter, so `UnknownCallback`;
     - partial application: neither a lambda nor a saturated `Def`, so
       `UnknownCallback`;
     - a lambda returning its parameter twice in a record
       (`a => { x = a, y = a }`): charged 206, the same as the
       equivalent definition. That is an overcharge, since the machine
       made no copy, but it is precision, not soundness.
3. **Do the three costs agree?** The verdict and `f.time` agree by
   construction: `time.rs` reads the verdicts (`time.rs:2957`, `3188`).
   The machine disagrees on B1 and S1, where both of the others say in
   place. Shapes the audit is missing:
   - the rotation (`keepRotated`, `keepRotatedB`);
   - a hand-over at a position (`keepBoxed`, `keepInLambda`), pinned as
     known-wrong or added with S1's fix;
   - the nested HOF;
   - `twice`.
4. **Do groups still settle?** Yes. The change adds roots to results
   monotonically (a lambda returning its parameter now gives
   `Param(i)` where it gave `Fresh`). The busy guard is per judgement, so
   it adds no state across rounds, and `lambda_result`'s paths grow only
   through `follow`, the mechanism variables already use, which SW-7087's
   retry without constructor steps and the 8-round cap (opaque fallback,
   sound) bound. `Own::Fails` changes reasons only. I didn't find a new
   source of growth per round, and the lane's 47 identical examples
   include recursive ones.
