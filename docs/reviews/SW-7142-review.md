# SW-7142 independent review: result summaries through a lifted `match`

Opus paper review of `lane/SW-7142` (8e02424a3), 17 Dec 2026, by the
method of SW-7131's review: the machine (`run --machine --profile`,
"array copies") is the referee, the bug to fear is an undercharge (no
warning and a lower `f.time` where the machine copies), and a probe of a
call counts only if the callee is recursive and shows up in the profile.

## Verdict

**Not ready: one undercharge, in part (1).** The list of parameters a
call's result "holds" (`consume.rs:2824`) is read off the callee's
`Res::From` sources only. A `Source::Result(k)` (the result of callback
parameter `k`) is counted as holding `k` alone. But the callee may hand
any of its parameters to that callback, and the callback's result holds
what it was handed. So an argument the callee passes into the callback is
treated as let go of at the return, while the result really holds it.
Every shape of this kind below undercharges: no warning, and `go.time`
drops from about 111 to about 60, while the machine copies the array.

Parts (2) (`Own::Nothing`) and (3) (field by field, `Source::Shared`)
found no undercharge: the result was right in every probe.

## Blocking

**B1. A parameter handed to a callback whose result is returned isn't
counted as held.** `consume.rs:2824-2834` (the `held` list pushed to
`An::results`) maps `Source::Result(i)` to `Some(i)`, and
`gone_with_call` (`:3051`) then skips the call's argument for every other
parameter. The smallest case, `k6`:

```
def h (c: Array Nat) (s: Array Nat) (mk: Array Nat -> Array Nat) (k: Nat): (Array Nat, Array Nat) :=
  match k with
    | Succ j => h c s mk j
    | 0 => (s, mk c)
def go (count: Nat): Nat :=
  let cells := Array.replicate count 0
  match h cells cells (x => x) 2 with
    | (r, q) => (r.set 0 1).size + q.size
```

`h`'s summary is `.fst` from `s`, `.snd` from the result of `mk`, so
`held = [1, 2]`. Judging `r` follows `s` to `cells`, whose other use (as
`c`) is skipped because `c` isn't held. But `mk c` puts `cells` in `.snd`.
The machine copies 1 (50 elements); the lane gives no warning and
`go.time` 59 (main: a warning, 110).

The same with a record (`k1`, `k2`: `same := { cells, n }` passed as `s`
beside `cells`, the motivating shape of the change plus a callback), with
a named function (`k3`, `ident`), and with a record literal argument
(`k5`, `h { cells, n = 0 } cells (x => x.cells)`). All four: machine 1,
lane 0 warnings, `go.time` about 60 against main's about 111.

The lane's argument ("A callee's `Res::From` lists every parameter its
result may hold part of", `docs/reviews/SW-7142-result-summary.md`, and
the module doc at `consume.rs:55`) is true for `Param`, `Part` and
`Within`, not for `Result`.

Fix: when `from` has a `Source::Result(_)`, treat every parameter as held
(`(0..args.len()).collect()`), as is done for `Shared`. A finer version
would add the parameters the callback is handed (the `Param`, `Part` and
`Within` sources in `summary.hands` for that `k`, all parameters for a
`None` entry or a `Result` source in them), but nothing found needs it:
`Store.step`'s result has no callback source, so the motivating case
should keep its improvement (to confirm on the rebuilt binary with
`Aoc.Common`). Add `k6` and `k2` as cost_audit pairs and machine cases.

## Should fix

**S1. Document the remaining assumption.** Once B1 is fixed, (1) rests on
"a callee's result holds only what its sources name, plus anything any
callback was given". Say so in the doc of `An::results` and in the module
doc, so a later `Source` variant is checked against it.

## Nits

- `consume.rs:1981-1986` (`tail_result`): a field's type that isn't a bare
  parameter (`f => Some(f)`, `List a`, `Pair a Nat`) is in the data
  declaration's context, but it is passed down as if it were in the
  result type's. That only loses precision (a variable read from it is
  never a `Data`, so the field ends as `Shared`), but a comment saying so
  would save the next reader the check.
- `consume.rs:585` (`param_holds_nothing`): its doc could say that a
  `Sort` parameter (a type) counts as holding nothing, which is right
  because it is erased.

## What I checked and found sound

- **Effects** (`c3`, `c3b`, `c6`): a callee that stashes `c` with
  `State.put` or `State.modify` while returning `s`. Every caller I could
  write runs the callee under `State.run`'s thunk or inside an effectful
  function lowered with lambdas, and the capture check fails first, so
  the lane warns and the machine copies. I didn't find a way to reach the
  rule with an effect, but I didn't prove there isn't one.
- **Closures in the result** (`c1`, `c2`, `d6`): a lambda or partial
  application that captures `c`, returned beside `s`, and a record field
  holding such a function. All warn; machine 1.
- **The array returned beside the record** (`c4`), and mutual recursion
  where only the other function returns it (`c5`): warn; machine 1.
- **Uses outside the call** (`o4`: `[cells]` built before the record;
  `o5`: `cells.size` after the call; `o6`: two calls with the same
  arguments): warn; machine 1.
- **Precision gained** (`o2`: the result changed directly,
  `(f cells same 2).cells.set`): main 1, lane 0, machine 0.
- **Fields that alias** (`d1`: `dup c` split into `.a` and `.b`; `d2`:
  `{ a = s.cells, b = s }`; `d3`: `.snd` a type-variable `keep c`; `d4`:
  `[c].map`; `d5`: polymorphic `dup`): all warn; machine 1. A field judged
  unshared has passed `last_use` over the whole leaf, so another field
  holding the same array fails it.
- **`Own::Nothing`**: `holds_nothing` refuses a type variable, a function
  type, a definition (an alias) and `Array` anywhere in a data type's
  arguments or fields; `Array` is the only builtin array-backed type
  (`grep Builtin::`). `d5` (a type variable instantiated to an array)
  warns.
- **cost_audit**: the four new machine cases use recursive callees, as
  required. Their verdicts, `.time` and the machine agree.

## Probes

In
`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/r7142/`
(`run.sh NAME…`, with `hdr`; binaries copied there as `sw-main` and
`sw-lane`). Warnings counted on main and on the lane; the machine column
is the lane binary's `run --machine --profile`; every callee is recursive
and appears in the profile. `go.time 50` was read with `eval` on a
`def tm: Nat := go.time 50` appended to the probe (`t_*.sw`).

| Probe | Shape | main | lane | Machine | `go.time` main → lane | |
|---|---|---|---|---|---|---|
| `base` | lane's `n1b` | 1 | 0 | 0 | 113 → 62 | agrees |
| `k1` | `(s, mk c)`, `mk` a lambda building a record | 1 | 0 | **1** | 112 → 61 | **undercharge (B1)** |
| `k2` | `(s, mk c)`, `mk = x => x` | 1 | 0 | **1** | 111 → 60 | **undercharge (B1)** |
| `k3` | as `k2`, `mk` a named function | 1 | 0 | **1** | 112 → 61 | **undercharge (B1)** |
| `k5` | record literal as the callback's input | 1 | 0 | **1** | 111 → 60 | **undercharge (B1)** |
| `k6` | `h cells cells (x => x)` | 1 | 0 | **1** | 110 → 59 | **undercharge (B1)** |
| `k4` | the callback's result is the whole result | 1 | 1 | 0 | – | overcharge |
| `c1` / `c2` | lambda / partial application capturing `c` returned | 1 | 1 | 1 | – | agrees |
| `c3` / `c3b` / `c6` | `c` stashed in `State` | 1 | 1 | 1 | – | agrees (capture) |
| `c4` | `(s, c)` | 1 | 1 | 1 | – | agrees |
| `c5` | mutual: `pong` returns `(s, c)` | 1 | 1 | 1 | – | agrees |
| `o1` | `c` never read, `s` returned | 0 | 0 | 0 | – | agrees |
| `o2` | result changed directly | 1 | 0 | 0 | – | agrees (gain) |
| `o3` | `f cells cells`, `s` returned, changed directly | 0 | 0 | 0 | – | agrees |
| `o4` | `[cells]` built before the record | 1 | 1 | 1 | – | agrees |
| `o5` | `cells.size` after the call | 1 | 1 | 1 | – | agrees |
| `o6` | two calls with the same arguments | 1 | 1 | 1 | – | agrees |
| `d1` | `dup c` split into two fields | 1 | 1 | 1 | – | agrees |
| `d2` | `{ a = s.cells, b = s }` | 1 | 1 | 1 | – | agrees |
| `d3` | `(c, keep c)`, `keep` polymorphic | 1 | 1 | 1 | – | agrees |
| `d4` | `(c, [c].map …)` | 1 | 1 | 1 | – | agrees |
| `d5` | polymorphic `dup` on an array | 1 | 1 | 1 | – | agrees |
| `d6` | record with a function field capturing `cells` | 1 | 1 | 1 | – | agrees |

## Recheck (0b9685fbc, 17 Dec 2026)

**Not yet: B1 is fixed, but a second shape of it is left (B2).** The fix
(`consume.rs:2837`: a `Source::Result` in the summary makes every
parameter held, as `Shared` does) is right, and the docs (S1) and nits
are done. All 31 old probes, rerun on the rebuilt lane binary, now agree
with the machine or overcharge: `k1`, `k2`, `k3`, `k5`, `k6` warn (machine
1). The rest are as before: `base` and `o2` still have no warning, and
the machine makes no copy. The new cost_audit cases `resultHands` (`k2`)
and `resultHandsTwice` (`k6`) are real recursive calls.

**B2. A function taken out of a record parameter and applied.** In
`(s, cb.f c)` the head is the projection `Cb.f`, given more arguments
than its arity. `judge`'s `Term::Def` arm (`consume.rs:2808-2850`)
judges such a call through the projection's summary, which names only
the record (`cb`). The extra argument `c` names nothing, so `held` leaves
it out and `gone_with_call` skips the caller's `cells`, although the
function's result holds it. On main this was hidden: the whole result
was then judged, and the caller's other use of `cells` failed it.

- `r1`: `h c s cb k` returns `(s, cb.f c)`, called as `h cells cells
  { f = x => x, m = 0 } 2`, and the caller changes `.fst`. The machine
  copies 1; the lane gives no warning (main warns).
- `r7`: the motivating shape. A record `s` holds both `cells` and a
  function `f`, and `h c s k` returns `(s.cells, s.f c)`. The machine
  copies 1; the lane gives no warning (main warns).
- `r1q` is `r1` with `Array.replicate count 0` written again in place of
  `cells`. A `let` makes them the same term (`cse3`), so it is `r1`.

`go.time` isn't made for these (`E-NO-TIME`: it calls a function from
data), so only the warning is wrong; no `.time` undercharges.

Fix: where a call has more arguments than its callee's arity, count every
argument as held (the function it returns may keep any of them). The
place is where `held` is built, or better, in `judge` before the summary
is used, so the extra arguments are never judged as named nothing. Add
`r1` and `r7` as machine cases.

New shapes the coordinator asked for:

| Probe | Shape | main | lane | Machine | |
|---|---|---|---|---|---|
| `r1` | callback in a record field, `(s, cb.f c)` | 1 | 0 | **1** | **undercharge (B2)** |
| `r7` | record holding the array and the function, `(s.cells, s.f c)` | 1 | 0 | **1** | **undercharge (B2)** |
| `r1q` | `r1` with the array written twice (one term) | 1 | 0 | **1** | **undercharge (B2)** |
| `r1m` / `r1n` | `cb.f c` as the whole result, `cells` read after / not | 1 / 1 | 1 / 1 | 1 / 0 | agrees / overcharge |
| `r1g` | as `r1m`, the record holding a named function | 1 | 1 | 1 | agrees |
| `r1p` | `(s, cb.f s)` | 1 | 1 | 1 | agrees |
| `r6` | callback inside an `Option`, matched then applied | 1 | 1 | 1 | agrees |
| `r2` | callback passed on to a nested recursive `apply mk c` | 1 | 1 | 1 | agrees |
| `r3` | callback's result one field of a record, `{ a = s.cells, b = mk c }` | 1 | 1 | 1 | agrees |
| `r4` | `Result` source in a mutual group (`pong` returns `(s, mk c)`) | 1 | 1 | 1 | agrees |
| `r5` | callback returns a `Nat` (`x => x.size`) | 1 | 1 | 0 | overcharge (a `Result` source now holds everything) |
| `cse3` | `h cells (Array.replicate count 0)`, `(s, c)` | 1 | 1 | 1 | agrees |

## Recheck 2 (38e7f8509, 17 Dec 2026)

**Approve.** B2 is fixed, and I found no undercharge in the 42 probes
rerun or in four new ones around over-applied calls. In every probe where
the machine copies, the lane warns.

How the fix works (`git diff 0b9685fbc 38e7f8509 -- crates`): in
`judge`'s `Term::Def` arm, a call given more arguments than its callee
takes is `NotOwned`, unless its result type holds no array. It is never
judged through the summary. So the wrong claim in `h`'s own summary
(`cb.f c` read as part of `cb`) is no longer made, and the result becomes
`Shared`, which makes every parameter held. That is better than my
suggestion, which only patched the caller's side. The `result_holds_nothing`
check before it strips one `Pi` per argument, past the arity into the
returned function's type, so it reads the type of the applied result.

Rerun on the rebuilt lane binary:

- `r1`, `r1q` and `r7` (B2) now warn; the machine copies 1 in each.
- `k1`, `k2`, `k3`, `k5` and `k6` (B1) still warn; `go.time` is back to
  a charged copy (`k2` 111, `k6` 110, as on main).
- The gains are kept: `base` and `o2` have no warning, the machine makes
  no copy, and `base`'s `go.time` is 62 (main 113).
- Every other probe is as in the first recheck.

New probes, all with `h` recursive and in the profile:

| Probe | Shape | main | lane | Machine | |
|---|---|---|---|---|---|
| `v1` | a local `let g := cb.f`, then `(s, g c)` | 1 | 1 | 1 | agrees |
| `v2` | a function returned by a recursive call, then applied: `(pick cb 1) c` | 1 | 1 | 1 | agrees |
| `v3` | a partial application `keepArr c` stored in a local record, then `r.g 0` | 1 | 1 | 1 | agrees |
| `v4` | a partial application capturing `cells` passed as a callback | 1 | 1 | 1 | agrees |

Left as known overcharges, the safe direction: `r5` (a callback that
returns a `Nat` makes every parameter held), `r1n`, `k4`.
