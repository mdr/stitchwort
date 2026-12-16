# SW-7093 review: positions in the hands list

Opus paper review, 16 Dec 2026, of `lane/SW-7093` (1cb1691f4) against
`main` (43f60e711). Probes were run with the lane's release binary and
main's; the files are in the review's scratch folder and reproduced below.

**Verdict: blocking.** One new undercharge: a callback's result that was
placed deeper than `MAX_PLACE` and then read back up (`x.a`) looks like it
sits at an exact position, and the new "follow the path past the position"
rule follows the wrong rest of the path into it. On main the same program
was a copy (warning, time 118); on the branch it is judged in place (no
warning, time 17) while the machine copies 100 elements. The same root
cause is already on main through SW-7087's result places (B2). Everything
else checked out: the "skip a source on another field" rule, positions
through `pass_on`, the fixed point over folds that swap fields, and group
settling.

## Blocking

### B1. A cut-off callback result regains an exact position (new in this lane)

`place` (consume.rs:230-245) cuts a placement at `MAX_PLACE` steps; a
`Root::Result` cut there "sits somewhere at or below `at`". `follow`'s
`Meet::Holds(below)` arm (consume.rs:294) strips the path's prefix and
keeps `below` with no record that it was cut, so `x.a` of a value with
`g 0` placed at `[a, b, c, d]` (cut to `[a, b, c]`) gives `Result(g)` at
`[b, c]`, two steps, which `sources_of` (consume.rs:2566, `at.len() <
MAX_PLACE`) accepts as exact. `handed` (consume.rs:1957-1985) then meets
the callback's path `[b, c, d, e]` with `[b, c]`, gets `rest = [d, e]`
instead of `[e]`, and judges the callback's result at the wrong field. Steps
are indices, so a wrong rest is often well typed:

```
namespace Probe
import Std (Array, Nat)
def hundred: Array Nat := Array.replicate (count := 100) 0
type R = { e: Array Nat, f: Array Nat }
type C = { z: Nat, d: R }
type B = { c: C }
type A = { b: B }
type X = { a: A }

def callee (g: Nat → R) (h: A → Nat): Nat :=
  let x: X := { a = { b = { c = { z = 0, d = g 0 } } } }
  h x.a

def pushE (y: A): Nat := (y.b.c.d.e.push 1).size

def grow (array: Array Nat): Nat := callee (n => { e = array, f = Array.replicate 3 0 }) pushE

def keep (array: Array Nat): Nat := grow array + array.size
```

| | warning | `keep.time hundred` | machine copies |
|---|---|---|---|
| main | W-ARRAY-COPY (callback's parameter) | 118 | 1 (100 elements) |
| branch | none | **17** | 1 (100 elements) |

`rest = [d, e]` = `[Field 1, Field 0]` lands on `f`, the fresh
`Array.replicate 3 0`, so the push is judged in place. The verdict, `f.time`
and the reference counter all agree on no copy (they read the same
verdict), so the cost audit would not see it unless this shape were in its
machine list.

Only the named-callback route (`handed`) shows it in the probes; the lambda
route (`callback_param` → `passed_to` → `follow`) refuses a path past a
`Result` (consume.rs:282), and a variant with `y => (y.b.c.d.e.push 1).size`
warns on both binaries (time 116). Positions in `passed_to`
(consume.rs:1938, `place(at, here)`) take the same wrong `at`, so a lambda
handed a cut-off `Result` gets its roots placed too shallow; I found no
probe where that turned into an `Apart` skip, but the argument for it is
only "the true position extends the wrong one", which holds for prefixes
and nothing more.

The same program with `g 0` three steps deep (no cut: `B = { z: Nat, d: R
}`, path `.b.d.e`) charges correctly (warning, 115), which confirms the
cause.

**Fix:** make a cut explicit rather than inferred from the length: a flag
on `Placed` (`exact: bool`, false when `place` truncates, kept by
`follow`'s `Holds` arm), with `sources_of`, `placed_sources` and the
`Res::From` builder (consume.rs:1520-1530) refusing a non-exact `Result`
(fail the handing over / `Res::Unknown`). `follow`'s `Into` arm already
refuses a path past a `Result`; it should also refuse a non-exact one with
an empty rest. Add B1 and B2 to the cost audit's machine list.

### B2. The same hole in result places (already on main, SW-7087)

`Res::From` keeps `(at, Source::Result(k))` at whatever position the body's
judgement gave (consume.rs:1520-1530), cut or not, and the call's
`Meet::Into(rest)` (consume.rs:2313) follows `rest` into
`callback_result`. With the callee returning `x.a` instead of handing it:

```
def callee (g: Nat → R): A :=
  let x: X := { a = { b = { c = { z = 0, d = g 0 } } } }
  x.a

def grow (array: Array Nat): Nat := ((callee (n => { e = array, f = Array.replicate 3 0 })).b.c.d.e.push 1).size
def keep (array: Array Nat): Nat := grow array + array.size
```

Main and branch both: no warning, `keep.time hundred` = 16, machine copies
1 (100 elements). Not introduced here, but it is the same fix, so it
belongs in this lane (or a ticket filed straight after, blocking nothing
else). A `Result` placed at exactly `MAX_PLACE` steps with no `x.a` in
between hits the `Into` arm with a cut position too, so the flag has to
cover both arms.

## Checked and sound

- **Skip a source on another field** (`handed`, consume.rs:1963-1967).
  Sources come from judging the argument the callee builds at the call, so
  their positions are where the value really sits (apart from B1's cut); an
  `Apart` source is a different field or constructor of the handed value
  and the changed array can't be in it. Each call of the callback adds its
  own sources (`and_hands`), so `if c then f (Some a) else f (Other b)`
  keeps both and the path picks the matching one.
- **Lambdas that rebuild or swap fields** before changing: the lambda's
  parameter roots are placed (`passed_to`, consume.rs:1938) and `judge`
  follows record literals, so `({ l = t.r, r = t.l }).r` reaches the
  argument and `.l` reaches the fresh part. Probes p4 (fold whose callback
  swaps and pushes) and p6 (recursion building with `f (walk k p f)`
  that swaps each step) both charge the copy (127, 126) and the machine
  copies once each.
- **A handed value used twice** (`f { l = p, r = … } p`, p2) and **two
  parameters handed the same argument** (`pair a a (d => …)`, p3): both
  copy on main and branch (211, 210), as before.
- **Positions through `pass_on`** (p5: `outer q g := inner q g`, `inner`
  hands `{ l = fresh, r = p }`): the branch charges the copy at `keep` (113,
  warning "used again afterwards"); main gave E-NO-TIME. `placed_sources`
  keeps the lengths in bounds.
- **Cyclic callbacks that move the handed value** (p7: `hand k p (d => f {
  l = d.r, r = d.l })`): the group settles and charges the copy (116; main
  115 with a callback-parameter warning); machine 1 copy.
- **Settling.** Hands positions are at most `MAX_PLACE` steps over the
  program's finitely many field indices, so the group loop's summaries
  range over a finite set; the loop is still capped at 8 rounds, then
  opaque (no hands: every callback a copy), which is sound. `lambda_result`'s
  fixed point is unchanged and still capped at 8 rounds.
- **The cap.** `sources_of` refuses a `Param` that is not whole and a
  `Part`; `placed_sources` refuses past `MAX_PLACE` (`MAX_PLACE - 1` for a
  `Result`, matching `sources_of`'s `<`). Sound apart from B1.

## Should fix

- **S1. Audit shapes missing** (`crates/driver/tests/proofs/cost_audit.rs`).
  The new shapes all hand a `Param`. None hands a callback's result at a
  position (`f { l = g 0, r = … }`), passes a positioned callback on
  (p5), or swaps the handed value round a recursive call (p6, p7). Add
  those with B1 and B2 to `LAST_USE` and to
  `a_time_that_charges_no_copy_makes_none_on_the_machine`: B1 shows the
  machine list is the only one of the three costs that disagrees.
- **S2. The `copy_tree` guards surface as E-NO-TIME** (time.rs:694-697,
  706-708). They are the right backstop, but a path past an array or
  through a missing constructor means the analysis followed something
  wrongly; `record` (consume.rs:1740-1747) already turns a placement below
  an array into `NotOwned`. Doing the constructor check there too would
  give the user a W-ARRAY-COPY warning and a time, not a missing `.time`.
  No probe reached either guard.

## Nits

- `Sources`' doc (consume.rs:346-353) says positions are "at most
  `MAX_PLACE` deep"; a `Result` is at most `MAX_PLACE - 1`. Say why (a cut
  `Result` at `MAX_PLACE` has no exact position), or point at the flag
  once B1 is fixed.
- `handed`'s `Meet::Holds(_) => Err` (consume.rs:1967) comment says "one
  below the array would be a path the analysis followed wrongly"; it
  returns `UnknownCallback`, so the warning blames the callee. Fine as a
  copy; the reason is a little misleading.

## Probes

All `check` with `STITCHWORT_JOBS=2`; machine figures from `run --machine
--profile`, the `keep` of each probe applied to a 100-element array.

| probe | shape | main | branch | machine |
|---|---|---|---|---|
| p1 | B1, named callback, `x.a` of a cut `Result` | 118, warns | **17, silent** | 1 copy |
| p1b | p1 with a lambda callback | 116, warns | 116, warns | — |
| p2 | handed twice, `f { l = p, .. } p` | 211, warns | 211, warns | — |
| p3 | `pair a a`, two parameters | 210, warns | 210, warns | — |
| p4 | fold swaps fields and pushes | 127 | 127 | 1 copy |
| p5 | positions through `pass_on` | E-NO-TIME | 113 | — |
| p6 | recursion swaps the handed value | E-NO-TIME | 126 | 1 copy |
| p7 | cyclic callback wrapping `f` | 115 | 116 | 1 copy |
| p8 | B2, result of `x.a` | **16, silent** | **16, silent** | 1 copy |
| p9 | p8 three steps deep (no cut) | — | 115, warns | — |
