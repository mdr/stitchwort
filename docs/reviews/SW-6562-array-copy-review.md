# SW-6562 review: `result_holds_nothing` in the array ownership analysis

Branch `lane/SW-6562`, commit 6aadbba3c. Reviewed on 11 Dec 2026 against `main`.

**Verdict: merge with one fix** (F1 below, about 10 lines in `result_holds_nothing`,
plus one example). Everything else I probed is sound.

## First, what a wrong verdict can and can't do

The brief's worst case, an in-place `set` changing an array someone else can
still see, **can't come from this analysis**. Neither runtime reads its
verdicts:

- The machine (`crates/rt/src/prims.rs`, `unshared`) changes in place only when
  `Rc::get_mut` succeeds, and copies otherwise.
- The native compiler (`crates/native/src/n1.rs`, `array_set`) tests the
  strong count and takes the slow path, which copies, when the count isn't 1.
- `consume_sites` / `Verdict` are read only by `time.rs` (the charges in
  `f.time`), `array_copy.rs` (W-ARRAY-COPY) and `reference::count_calls_charging`
  (the cost audit, which takes the same verdicts and adds them up). No path in
  `crates/rt`, `crates/native`, `crates/js` or the driver's run code reads them.

So a verdict that is wrongly "in place" can't change a program's output. What it
does do:

1. **`f.time` undercharges.** A copy of `size + 1` is charged 1, so the time
   function is lower than what the machine does. A proved bound on `f.time`
   (the AoC Big-O proofs) then says less than it seems to about the real
   program.
2. **W-ARRAY-COPY goes silent** where the machine really copies.

Both are real costs; (1) is the one that matters. The runtime's copy note
(`note: an array was copied N times …`, at 10 copies and 10,000 elements) is the
cross-check, and it is what the probe below uses.

## F1 (fix before merge): an existential field makes the walk say "holds nothing"

Inside a field, the walk accepts any `Term::Var`, on the grounds that "a
variable is a parameter of the data type, standing for an argument already
checked". But a field's type is in the context of the parameters **and the
earlier fields** (`Ctor::fields` doc, `crates/core/src/globals.rs:806`). A
variable naming an earlier field isn't a checked argument: in
`MkBox (t: Type) (v: t)`, `t` is a sort (accepted), and `v: t` is a variable
(accepted), so `Box` "holds nothing", yet `v` can be any array.

Probe (`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/p1/src/Probe/Main.sw`, a project with `sources: [src]`):

```sw
namespace Probe.Main
import Std (Array, Nat)

type Box: Type 1 = | MkBox (t: Type) (v: t)

type Out: Type 1 = { arr: Array Nat, box: Box }

def wrap (a: Array Nat): Box := MkBox (Array Nat) a

def step (a: Array Nat): Out := (let b := wrap a; { arr = a.set 0 5, box = b })

def fresh (n: Nat): Nat := (step (Array.replicate 2000 n)).arr.getOr 0 7

def main(): {IO} () :=
  let total := fresh 1 + fresh 2 + fresh 3 + fresh 4 + fresh 5 + fresh 6 + fresh 7 + fresh 8 + fresh 9 + fresh 10
  IO.print "total ${total} time ${fresh.time 1}"
```

`stitchwort run Probe.Main.main`:

| | W-ARRAY-COPY | `fresh.time 1` | machine's copy note |
|---|---|---|---|
| main | at `a.set 0 5` in `step`: "used here too, and still held" (correct) | 4007 | 11 copies, 22,000 elements |
| lane | **none** | **2007** | 11 copies, 22,000 elements |

The output (`total 50`) is the same on both, as it must be. But the lane
charges the `set` 1 while the machine copies 2,000 elements every time, and
says nothing. The second change (`owned` returning `Ok(Vec::new())` for such a
call) rides on the same judgement, so it goes wrong in the same cases and is
fixed by the same change.

**Fix.** Carry the field's position instead of a bool, and accept a variable
only when it reaches past the constructor's earlier fields to a parameter:

```rust
// Some(k): inside field k of a constructor, where a variable with index
// k or more is a parameter of the data type (an argument already checked)
// and one below k is an earlier field, which can hold anything.
let mut work: Vec<(&Term, Option<usize>)> = vec![(ty, None)];
...
    Term::Var(ix) if field.is_some_and(|k| *ix >= k) => {}
...
    work.extend(args.iter().map(|a| (&**a, field)));
    ...
    for (k, ((_, f), erased)) in ctor.fields.iter().zip(&ctor.field_erased).enumerate() {
        if !erased { work.push((f, Some(k))); }
    }
```

(No binders are entered below a field: a `Pi` already returns false, so the
index never needs shifting.) Add the probe's shape as an `examples/accept`
file with `-- expect-warning: W-ARRAY-COPY`, which fails on the lane as it
stands and passes with the fix. The same fix covers the GADT form,
`| MkAny (t: Type) (v: t): Any t`.

No std type has this shape today (`Effect.Effects` has `res: op → Type`, a
function, already refused), so nothing in std or `aoc/` changes; it's a hole
for user code.

## What I checked and found sound

- **Effects and abilities.** An effectful call's kernel result is
  `Effect.Comp op res a`, whose `Call` constructor has a function field
  (`rest: res o → Comp …`), so the walk returns false. Probe: `stash (a) :
  {State (Array Nat)} Nat := (State.put a; 0)` then `let r := stash a; a.set 0
  …` warns on both main and the lane. IO is the same type. There are no
  mutable natives outside abilities.
- **Native and opaque types.** No registry data type has a run-time form that
  can hold a value its declared constructors don't show (`Text`, `Int`,
  `Float`, `Rat`, `Char` hold numbers and bytes; `Map` is walked through its
  declared fields, and a `Quot` or a type-level `def` anywhere returns false).
  `Array` itself is caught by the registry check before its fields are walked.
- **Function fields, nested.** Any `Pi` anywhere in the walk returns false.
- **Recursive and mutual types.** `seen` stops the field walk; each
  occurrence's arguments are still walked every time, so `Pair (Wrap Nat)
  (Wrap (Array Nat))` is refused at the second `Wrap`. Terminates.
- **Indexed families.** Index arguments are walked; a variable or computed
  index (`Succ n`) outside a field returns false. Conservative.
- **Polymorphic callees.** The declared type is used, and a type variable in
  the result (outside a field) returns false, so `first [b] (x: b) (a): b`
  at `b := Nat` is a missed opportunity, never a hole.
- **Partial application.** Fewer arguments than parameters leaves a `Pi`:
  false. Over-application (`reader a 0`, where `reader (a): Nat → Nat`
  captures `a` in its closure) peels through the declared function result to
  `Nat`: judged in place, which is right, since the closure is applied and
  dropped before the `set` runs (strict evaluation).
- **Borrow and the last use.** A `Borrow` use only stops counting as a hold;
  it doesn't move the change. A callee with a `Nat` result that itself changes
  its argument (`bump (a): Nat := (a.set 0 9).getOr 0 0`) is still charged the
  copy at its call by its summary (`let r := bump a; a.set 1 r` warns at
  `bump a` on both), and the later `set` is in place on the lane, which matches
  the machine: `bump` copied its own, and `a` is unique again when it returns.
  Nothing is lazy: a plain call finishes before the next one starts, and a
  lambda that captures the array is still `Captured`.

## Smaller notes (no action needed for merge)

- The doc comment says "no type variable that could stand for one"; with the
  fix it is accurate. W-ARRAY-COPY.md's new sentence is fine as it is.
- The Day15 rewrite drops `Starting.advance` and nothing else refers to it.
