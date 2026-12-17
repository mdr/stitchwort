# SW-7142: a result summary through a lifted `match`

Opus lane, 17 Dec 2026. The machine (`run --machine --profile`, "array
copies") is the referee; the bug to fear is an undercharge, a copy the
machine makes with no warning (and a lower `f.time`).

## The problem

`Store.applyAllKeeping` (aoc `Aoc/Common/Solver.sw:303`) warned that its
`match store.step pruning with` copies `store.cells`, which the machine
doesn't. Since SW-7131, `Store.step` changes the cells in place, so the
caller relies on `Store.step`'s result being unshared at `.fst.cells`.
`Store.step`'s result summary was `Unknown`, for three separate reasons,
each fixed here in `crates/elab/src/consume.rs`:

1. **The record passed beside its array.** `Store.step` builds `same :=
   { numbering, cells, … }` and passes the lifted helper both `cells` and
   `same`; the helper returns `same` in some arms. `same`'s `cells` part was
   judged at its `let`, where `cells`, passed to the helper afterwards, is
   used later. Now, while a call's result is judged through its callee's
   summary (`Res::From`), an argument for a parameter the callee's result
   names nothing of is let go of when the call returns, so it doesn't keep
   what the result holds shared (`An::results`, `gone_with_call`); a `let`
   whose judgement failed is judged again in that light (`rejudged`).
   This is probe `a1`.
2. **A `Nat` used twice.** The helper puts `number` in the trail and also
   passes it to `cells.set`; the second use of a variable failed the
   judgement whatever its type. A parameter of a type that holds no array
   (as `result_holds_nothing` reads types: `Nat`, `Option Nat`, a record of
   them; never a type variable or a function) is now `Own::Nothing`:
   unshared whatever else holds it, no last-use check.
3. **One field that may be shared.** The trail holds `old`, the cell that
   `pruning.keeps old` also read; `keeps` returns `Option (Set d)` with `d`
   a type variable, so that read may hold `old` and the trail field can't
   be judged unshared. The whole result was then `Unknown`. Now a leaf's
   result that fails as a whole is judged field by field through its
   record type, down to `MAX_PLACE` steps, and a field that fails is a new
   `Source::Shared` at its position: a caller whose path reaches it (into
   or holding it) is charged; one following a path to another field isn't.

With the three, `Aoc.Common` (`check --no-cache`) has no warning; before,
303:7 was its only one.

## Why it doesn't undercharge

- **(1)** A callee's `Res::From` names, through its `Param`, `Part` and
  `Within` sources, every parameter its result may hold part of, except
  through a callback: a `Result(k)` source holds whatever the callee handed
  callback `k`, which may be any parameter. So a summary with a `Result`
  (or `Shared`) source counts every parameter as held. (The first version
  counted `Result(k)` as holding only `k`; the independent review,
  `SW-7142-review.md` B1, found it undercharged `h cells same (x => x)`
  returning `(s, mk c)`, probes `k1`–`k6`; fixed, and in cost_audit as
  `resultHands` and `resultHandsTwice`.) An argument for an unheld parameter is therefore
  unreachable from the result once the call returns, and the result is
  taken only after it returns (strict evaluation; the cut is never before
  the call's end). Only uses that are that call's own arguments are
  skipped (`Occ::call`: a bare variable, or a field of a record literal
  written as the argument, at the same lambda level); a use anywhere else
  before or after still fails, including one after the call (`n3`,
  `cells` returned beside the call's result). A shared field (3) may hold
  any argument, so a summary with one names every parameter and nothing
  is skipped (`n9`, `n10`). The callee's own changes of those parameters
  are judged at the call as before (`Summary::drops`), not by this rule:
  the exemption is active only while a result is judged.
- **(2)** A value of a type with no array in it can't share one, so no
  change's copy depends on how often it is used. The type test is the
  existing `result_holds_nothing` walk with no arguments: a parameter's
  type naming an earlier parameter (a type variable), a function type or
  a definition (an alias) is refused.
- **(3)** A field judged unshared on its own has passed `last_use` for
  every root it relies on, over the whole leaf: any other use of those
  variables, in another field or anywhere else, fails it, so it can't
  alias the shared field. This is the argument `Own::Split` already rests
  on for `let`s. `Shared` in a hands list is impossible (`sources_of`
  never makes one) and is refused like `Within`.

## Probes

Warnings main → lane, machine copies on the lane's binary. All of
SW-7131's `r7131-probes/` (`r/`, 46 probes) and `r7131b/` (`rb/`, 34) were
rerun: every warning count is unchanged except `a1` (1 → 0, machine 0) and
`rb/s1` (2 → 1, machine 1: the remaining warning is the copy of the
top-level constant `mk`, the only copy the machine makes; the one gone was
inside the loop). Every probe where the machine copies still warns.

New probes (`SW-7142/n/` in the lane's scratchpad); the recursive callees
are in the profile, so not inlined:

| Probe | Shape | Warning | Machine |
|---|---|---|---|
| `a1` | SW-7131's `stepS`/`applyAll` | 1 → 0 | 0 |
| `n1b` | `a1` with a recursive `stepS` | 1 → 0 | 0 |
| `n1` | recursion inside the `match` (`stepS same None j`) | 2 → 1 | 0 |
| `n5` | `n1` through a recursive wrapper | 2 → 1 | 0 |
| `n2` / `n2b` | the `None` arm returns `(same, { cells, n })`: the array twice | 2 → 2 / 1 → 1 | 1 |
| `n3` | `(r, cells)`: the array returned beside the call's result | 2 → 2 | 1 |
| `n6` | `cells.size` read after the call | 2 → 2 | 0 |
| `n9` | the second field `[cells].map (x => x)` (shared, holds the array) | 1 → 1 | 1 |
| `n10` / `n11` | the second field a new list (shared); `.fst` changed / the list's arrays changed | 1 → 1 | 0 |
| `sp1` / `sp2` | a result whose second field is shared, new / holding the array | 1 → 0 / 1 → 1 | 0 / 1 |
| `s1` | `Store.step`'s shape, concrete types | 1 → 0 | 0 |
| `s1k` | `s1`, the caller reading `store.cells` after the call | 1 → 1 | 3 (one site) |
| `s2`, `s3`, `s4`, `s9` | `s1` with the trail, the tuple or `number` varied | 1 → 0 | 0 |

After the B1 fix, all of the independent review's probes (`r7142/`, 26)
were rerun on the rebuilt binary: `k1`, `k2`, `k3`, `k5`, `k6` (machine 1)
warn again; `k4` warns (machine 0, an overcharge as before); `base` and
`o2` keep the gain (1 → 0, machine 0); every other probe where the machine
copies warns. `r/`, `rb/` and `n/` are unchanged from the table above, and
`Aoc.Common` (`--no-cache`) still has no warning.

**B2 (the review's recheck).** A function read out of a record and
applied (`cb.f c`, `s.f c`) is a call of the field accessor with more
arguments than it takes. `judge` read it through the accessor's summary,
which describes the function value (part of `cb`), not what applying it
returns, so `h`'s summary said `.snd` relies on `cb` alone and the
caller's `cells` passed as `c` was let go of (`r1`, `r7`: machine 1, no
warning). Counting every argument as held, as the review suggested, isn't
enough: the wrong summary is `h`'s own. Now a call given more arguments
than its callee takes is never judged through the summary: it is
`NotOwned`, unless its result type holds no array. That is no looser than
before for any program (the summary was never right for such a call), so
it can only add warnings. `r1`, `r7` warn again; they are cost_audit
machine cases `resultField` and `resultBoth`, with verdict checks (no
pairs: `.time` can't call a function from data).

The remaining over-warnings: `n1`'s and `n5`'s are inside the helper (a
recursive call passed `same` and `cells` together, judged at the `let` of
`same`; SW-7131's `drops` exempts only a literal's field), `n6` (a read
after the call is a use after the `let`'s cut), `n10` (a shared field
names every parameter, so (1) is off). None is new.

## Tests

`cost_audit` gets `resultStep` (the `a1` shape, recursive) and
`resultKept` (the array returned twice), `resultSplit` (a shared field
beside an unshared one) and `resultSplitKept` (the shared field holds the
array): pairs, verdicts (`Fresh` for the two new, `NotOwned` for the
controls; main's binary warns on all four shapes, probes `n1b`, `n2b`,
`sp1`, `sp2`) and machine cases that check the callee is in the lowered
program.
