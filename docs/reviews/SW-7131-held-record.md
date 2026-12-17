# SW-7131 review: a record built before a branch holds its array only in the arms that use it

This is an Opus review of the Sonnet lane's step, 977e8e9dc on
`lane/SW-7131`, done on 17 Dec 2026, before the follow-up for the lifted
`match` (below). The machine (`run --machine --profile`, "array copies")
is the referee, and the bug to fear is an undercharge: no warning (and a
lower `f.time`) where the machine copies.

The change: a bare variable written as a field of a `let`-bound record
literal remembers that `let` (`Occ::holder`). In `last_use`, an earlier
plain use of the changed array that is such a field no longer fails the
change when every use of the record is in another arm of a `case` (or
`if`) the change is in, at the same lambda level (`holder_gone`). The
runtime drops a variable an arm doesn't use as the arm starts, so the
record holds nothing there.

## Verdict

**Sound; no undercharge found.** In every probe where the machine copies,
the lane's binary warns, as main's does. Every warning that went away is in
a probe where the machine makes no copy.

## Why it is sound

- The record can only be reached through its `let` variable, so its uses
  are all `occs` with its key. Aliases (`let other := same`), storing it
  (`(same, 1)`), passing it to a call, and reading it after the arms join
  are all uses outside the other arms, and keep it held.
- A use in a lambda has a deeper `lam` and keeps it held: a closure may
  run after the change.
- The test is on the arms of the change itself: a use in a sibling arm of
  a nested `case` inside the change's arm is exempt only if it is in a
  different arm of a `case` the change is also in. A use after the inner
  `case` joins, still inside the outer arm, keeps it held (`nest3`,
  `nest4`).
- A record that is never used holds nothing past its `let` (`unused`):
  the machine agrees.
- The same array in two fields gives two field uses with the same holder;
  both are exempt only under the same condition (`two`, `twoUse`).
- Only a bare variable as a direct field gets a holder; a nested literal
  or an expression (`{ inner = { cells }, .. }`, `cells.size`) gets none,
  so it is judged as before.

## Probes

`r/hdr` plus `r/NAME.b` in the lane's scratchpad; warnings on main →
977e8e9dc, and the machine's copies, which are the same on both. Each
`main` runs the path through the change.

| Probe | Shape | Warning | Machine |
|---|---|---|---|
| `base` | `if c then same else { cells = cells.set 0 7, .. }` | 1 → 0 | 0 |
| `join` | the record read after the arms join | 1 → 1 | 1 |
| `stored` / `storedUse` | `let box := (same, 1)`; `box` in the other arm / after the set | 1 → 1 | 0 / 1 |
| `dropAfter` | `same` read in the change's arm after the set | 1 → 1 | 1 |
| `nest1` / `nest2` | nested `if`s, `same` only in other arms | 1 → 0 | 0 |
| `nest3` / `nest4` | `same` read after an inner `if` joins | 1 → 1 | 0 / 1 |
| `armLet` / `armLet2` | the `let` inside an outer arm, the change in an inner arm; a sibling arm sets too | 2 → 1 / 2 → 2 | 0 |
| `two` / `twoUse` | `{ a = cells, b = cells }`; the other field read after | 1 → 0 / 1 → 1 | 0 / 1 |
| `unused` / `unusedIf` | the record never used | 1 → 0 | 0 |
| `before` | the set before the branch | 1 → 1 | 0 |
| `scrut` | the set in the condition | 1 → 1 | 1 |
| `lam` | `same` read in a lambda in the other arm | 1 → 1 | 0 |
| `rebind` | `let other := same`, `other` read after the set | 1 → 1 | 1 |

The remaining over-warnings (`stored`, `nest3`, `armLet2`, `before`,
`lam`) are precision losses where the optimiser moves or removes a use;
none is new.

## The follow-up (260:5)

977e8e9dc didn't fix `Store.step`'s lifted `match`, for three reasons, each
fixed in the follow-up commit:

1. **The wrong body.** The helper (`Store.step.%match3 s o cells n same`,
   in the probe `%match1`) re-creates `cells` as `s.cells` in its kernel
   body, so its summary said it changes `s.cells`; the runtimes run its run
   body, which reads `cells` from its parameter, and pass nothing for `s`,
   which that body never reads (`run_unread`). The analysis now reads a
   lifted `match`'s run body when its re-creations are only field reads and
   reading natives and it calls nothing the kernel body doesn't
   (`match_run_body`). A helper that re-creates a call that may change an
   array keeps its kernel body.
2. **The record passed beside its array.** The caller passes `same` and
   `cells` to the helper, which drops `same` as the arm with the `set`
   starts. A summary now records, for each parameter a change relies on,
   the parameters the callee has dropped before every such change
   (`Summary::drops`: used only in other arms, outside lambdas, nothing
   matched out of them, or passed on to a callee that drops them in turn;
   intersected over the changes, so a recursive group starts from none).
   At the caller, a use of the record (or of the array itself) passed bare
   to that call as such a parameter doesn't keep the array held, for the
   judgement of that call's argument only (`An::judging`).
3. **A literal passed instead of the record.** An outer helper with no
   run body (`let Some number := … else`) passes the helper a record
   literal `{ numbering, cells, … }` in place of `same`. A field of a record
   literal written as such an argument counts the same: the callee gets the
   only reference to the literal.

Probes (`h*`, `d*`, `l*`; warnings main → after, machine copies):

| Probe | Shape | Warning | Machine |
|---|---|---|---|
| `h1` (qH) | the record in an `if` arm, the set in a `match` arm | 1 → 0 | 0 |
| `h2` / `h3` / `h5` / `h7` / `h10` | the record read after the set, passed to a call first, read after an inner join, after the `match` joins, returned beside the result | 1 → 1 | 1 |
| `h4` / `h8` / `h11` / `h12` / `h13` | inner `if` arms; the `match` alone; a `let … else` before it; the `Store.step` shape (two of them) | 1–2 → 0 | 0 |
| `h6` / `h9` | the record matched apart in the arm; read in a lambda | 1 → 1 | 0 |
| `d6` / `l1` | a function dropping the record in the arm that sets, given it by name / as a literal | 1 → 0 | 0 |
| `d7` / `l2` / `l3` / `l4` / `d1` / `d3` | the callee reads the record after the set; the caller reads the array after; two fields; the record read after the set in place | 1 → 1 | 1 |
| `d8`–`d11` | alias, record read in the argument, passed twice | 1 → 1 | 0 |

No probe has a warning gone where the machine copies.

**Not fixed: the copy moves to the caller.** With `Store.step` now
changing `store.cells` in place, its caller `Store.applyAllKeeping`
(Solver.sw:303, `match store.step pruning with`) warns instead: its
helper changes the scrutinee's `.fst.cells`, and `Store.step`'s result
summary is `Unknown`, so the caller can't place it (`NotOwned`). The
machine makes no copy there. Probe `a1` (`applyAll`/`stepS`) reproduces
it: main warns in `stepS`, this branch in `applyAll`, the machine copies
nothing. Fixing it means giving a function whose result is built in a
lifted `match` a result summary (`Res::From`), a separate change.

## After the independent review (SW-7131-review.md)

The independent review found two undercharges in `Summary::drops`. My
probes hadn't caught them because the machine inlined every callee in
them, so no real call was made. Both are fixed, along with a third case
of the same kind in `holder_gone`:

- **B1.** A parameter the callee never reads, or only hands on to itself,
  is not passed at run time, and the caller holds the record through the
  call. `dropped` now keeps a parameter only if the callee reads it
  (`!run_unread`). Phase 1 now records a variable it skips as an unread
  argument (`Leaf::held`). Neither `holder_gone` nor `dropped` treats a
  record recorded that way as dropped (`x1`, `p4`, `p4c`, `u2`). An
  earlier attempt instead required a record to have at least one
  recorded use. That overcharged Solver.sw:257 (apparently the lifted helper
  re-creates `same` and never takes it) and `unused`, so it was
  replaced. A bare array passed unread a second time is not held: the
  machine makes no copy (`k3`), so `last_use` doesn't treat it as
  held.
- **B2.** The array passed twice, as the changed parameter and as a
  dropped one, is shared at the call. The exemption for a use passed to
  the same call now applies only to a field of a record literal, which
  holds its own reference (`q3`, `q3b`).

The cost audit gets recursive machine cases, each of which checks that
its callee is a function of the lowered program (not inlined): `recDrops`
by name and as a literal, the mutual `recPing`/`recPong`, and the copies
`recIgnores`, `recHandsOn` (by name and as a literal) and `recTwice`.
After the fixes, every probe in `r7131b/` and `r/` where the machine
copies warns. `Aoc.Common` has one warning, the known 303:7 overcharge
(`Store.step`'s result summary is `Unknown`; filed separately), and
no other.
