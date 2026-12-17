# SW-7131 independent review: held records, lifted `match` run bodies, `Summary::drops`

Opus paper review of `lane/SW-7131` (977e8e9dc, c386f4d21), 17 Dec 2026,
against the rule of SW-7107 and SW-7124: the verdict, `f.time` and
`charge_copies` must agree, the machine (`run --machine --profile`,
"array copies") is the referee, and an undercharge (no warning, a lower
`f.time`, where the machine copies) is the bug to fear.

## Verdict

**Not ready: two undercharges, both in `Summary::drops` (parts 3 and
4).** Parts 1 (`holder_gone`) and 2 (`match_run_body`) found no
undercharge. In both failing shapes the warning goes away and `f.time`
drops from 56 to 5 (no copy charged), while the machine copies the array.
The verdict, `f.time` and `charge_copies` agree with each other but not
with the machine.

The lane's own probes for parts 3 and 4 (`d6`, `l1`, `h1`–`h13`) don't
test a real call. In every one of them the callee or lifted helper is
inlined: the machine profile lists only `Probe.main` (or `Probe.step`).
So the machine never ran the call whose dropped parameter the change
relies on. The same holds for the new cost_audit machine cases
`holdCalleeFresh` and `holdLiteralFresh`, whose `dropsHeld` has `d6`'s
shape. A recursive callee isn't inlined, and every probe below that
makes a real call uses one.

## Blocking

**B1. A dropped parameter the callee never reads doesn't release the
record.** `consume.rs:3029` (`dropped`) counts a parameter as dropped
when *all* its uses are in other arms. That includes having no uses at
all, and having only the use of handing it on to itself (the runtime's
`dead_params` treats that as unread). On the machine, such a parameter
still holds the record when the change runs:

- `x1`: `walk cells same k` has `same` unused, and its recursion passes a
  fresh literal. The machine copies 1 (50 elements); the lane gives no
  warning and `f.time` 5. Main warns, with `f.time` 56.
- `p4c`: `same` is only handed on to `walk` itself. Copy 1, no warning.
- `u2`: the same callee, given a literal `walk cells { cells, n } 0`
  (part 4). Copy 1, no warning.

The callee only releases the record before the change when it actually
reads the parameter in another arm:

- `p4d` and `q1` (`same` returned in the other arm): no copy.
- `x3` (`same` only read there): no copy.
- `r1` (a mutual group): no copy.

I didn't pin down the runtime mechanism (a parameter with no read
appears not to be dropped at the arm's start). Fix: in `dropped`, keep
`j` only if the callee reads it (`!self.e.run_unread(self.id, j)`) and
it has at least one occurrence. Add `x1`, `p4c` and `u2` as machine
cases.

**B2. The same array passed twice, once as the changed parameter and
once as a dropped one.** `consume.rs:2972` (the
`dropped_by_call(c, o)` arm in `last_use`) exempts another use of the
*changed variable itself* when it is passed bare to the same call as a
dropped parameter: `g cells cells o 3`, where `g` sets `a` in one arm
and returns `b` in the other.

- `q3` / `q3b` (recursive `g`, so a real call): the machine copies 1;
  the lane gives no warning and `f.time` 5 (main: 56 and a warning).

At run time the first `cells` isn't its last use, so the callee gets a
shared reference (and possibly a lent one: `crates/rt/src/borrow.rs`,
"fed"). Dropping `b` in the callee doesn't make `a` unique. `p1`, the
non-recursive version, shows no copy only because `g` is inlined. The
record passed twice (`q4`: `g cells same same`) is fine, as is `q5`
(`g same same`, a conservative warning).

Fix: drop that arm, or require `o.key` to differ from the change's key.
The holder case it was meant for goes through `holder_gone`, which
needs no such arm for the array itself. Add `q3b` as a machine case.

## Should fix

**S1. Machine cases that don't exercise the call.** The cost_audit
machine list (`cost_audit.rs:3405`, `:3407`, `holdCalleeFresh` /
`holdLiteralFresh`) and the lane's probes test a callee the machine
inlines. Add recursive variants (`q1`, `q2`, `r1`, plus the B1/B2
controls) so the claim "the callee drops it first" is checked on a real
call.

**S2. `match_run_body` moves the charge out of the arm, and it then
applies on every path.** `m2`:

```
let c := s.cells
match k with
  | 0 => s
  | Succ j => … run { cells = c.set …, n = s.n } j
```

The helper's run body now changes its parameter `c`. The caller passes
`s` beside it, and the helper reads `s`, so the copy is charged at the
helper's call on every path, including `k = 0`, where nothing is set:

| `run.time` | main | lane |
|---|---|---|
| `k = 0`, size 50 | 3 | 54 |
| `k = 5`, size 50 | 298 | 354 |

The machine makes 5 copies (none at `k = 0`). This is an overcharge, and
the warning moves to the whole `match`. It is the same mechanism as the
lane's SW-7142 note (Solver.sw:303). In `s1` (the `Store.step` shape
driven by a recursive `loop`), `loop.time` also rises, 336 → 387, with
the machine copying only once (for the top-level constant `mk`, which
both binaries warn about). Add `m2` to SW-7143 (or SW-7142), and say in
the ticket that callers of `Store.step` get a higher `.time`.

## Nits

- `consume.rs:2069` (`record`): the intersection
  `drops.retain(|j| dropped.contains(j))` runs per root, so a change
  relying on two parameters adds the same `dropped` set to each. That is
  right, but the doc on `Summary::drops` could say "per root".
- `consume.rs:862` (`match_run_body`): the doc's "less the re-creations"
  could name what happens to a verdict at a re-created site the run
  body doesn't have (none is looked up; worth a sentence).

## `Store.step`'s `.time` (probe `s1`, the lane's `h13` shape)

| path | main | lane | machine on that path |
|---|---|---|---|
| Open → `set` (t0) | 74 | 23 | no copy |
| `q` None (t1) | 15 | 15 | — |
| `p` None (t2) | 3 | 3 | — |
| Within, narrowed (t3) | 129 | 28 | no copy |
| Within, same length, unchanged (t4) | 77 | 26 | no copy (main overcharged a copy on a path with no `set`) |

`step.time` goes down only where the machine makes no copy. Callers go
up (S2).

## Probes

They are in
`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/r7131b/`
(`run.sh NAME…`, with the lane's `hdr`). Warnings are counted on main and
on the lane; the machine column is the lane binary's `run --machine
--profile`. "Real call" means the callee shows up in the profile.

| Probe | Shape | main | lane | machine | Real call | |
|---|---|---|---|---|---|---|
| `x1` | callee never reads `same` (recursive) | 1 | 0 | **1** | yes | **undercharge (B1)** |
| `p4`, `p4c` | `same` only handed on to itself | 1 | 0 | **1** | yes | **undercharge (B1)** |
| `u2` | as `p4c`, given a literal | 1 | 0 | **1** | yes | **undercharge (B1)** |
| `q3`, `q3b` | `g cells cells`, `b` dropped | 1–2 | 0 | **1** | yes | **undercharge (B2)** |
| `p1` | as `q3`, non-recursive | 1 | 0 | 0 | inlined | |
| `q1` / `q2` | `same` returned in the other arm; by name / literal | 1 | 0 | 0 | yes | agrees |
| `q4` | `g cells same same` | 1 | 0 | 0 | yes | agrees |
| `q5` | `g same same`, changes `x.cells` | 1 | 1 | 0 | yes | overcharge |
| `p4d` | `same` returned in a third arm | 1 | 0 | 0 | yes | agrees |
| `x3` | `same` only read in the other arm | 1 | 0 | 0 | yes | agrees |
| `p4b` | `same` read in the recursing arm | 1 | 1 | 0 | yes | overcharge |
| `p5` | `same` read after the recursive call | 1 | 1 | 1 | yes | agrees |
| `r1` / `r2` | mutual group, drop / read after | 1 / 1 | 0 / 1 | 0 / 1 | yes | agree |
| `p2` | `same` also inside a kept literal argument | 1 | 1 | 1 | inlined | agrees |
| `p3` | `same` passed again as a kept parameter | 1 | 1 | 1 | inlined | agrees |
| `p6` | callee reads `same` after the `set` in one arm | 1 | 1 | 0 | inlined | overcharge |
| `p8` / `p8b` | callee ignores `same` (non-recursive) | 1 | 0 | 0 | inlined | untested by machine |
| `v1` / `v2` | record built, never used / used in the other arm; real recursive callee | 1 | 0 | 0 | yes | agrees (part 1 holds) |
| `w1`–`w3` | bigger non-recursive callees | 1 | 0 | 0 | `w2` only | `w2` agrees |
| `m1` | lifted `match` after the record `let` (recursive) | 1 | 0 | 0 | yes | agrees |
| `m2` / `m3` | lifted `match` on `s.cells`, `s` kept | 1 | 1 | 5 | yes | agrees on the verdict; `.time` overcharges (S2) |
| `s1` | `Store.step` shape driven by `loop` | 2 | 2 | 1 (constant) | yes | see table above |

The `f.time` values above were read with `eval` on `def tm: Nat := f.time …`
appended to each probe (`t_*.sw`).

## Recheck (fd0ef1990, 17 Dec 2026)

**Approve.** B1 and B2 are fixed, and no undercharge is left in the old
probes or in eight new adversarial ones. In every probe where the machine
copies, the lane warns, and its `f.time` charges the copy (56, as on
main). S2 (the charge moved to the lifted `match`'s call, `m2`, and
`loop.time` 387 in `s1`) is unchanged; it is an overcharge, filed under
SW-7142 and SW-7143.

How the fix works (`git diff c386f4d21 fd0ef1990 -- crates`):

- `dropped` keeps `j` only if the callee's run body reads it
  (`!run_unread`).
- `Leaf::held` remembers a variable passed bare to an unread parameter,
  and both `holder_gone` and `dropped` refuse a variable held so,
  anywhere in the leaf. That ignores arms, so it is conservative (`z1`).
- The same-call exemption in `last_use` now needs `Occ::in_literal`, so
  the bare array passed twice (B2) is a use again.

All the old probes, rerun on the rebuilt lane binary:

- `x1`, `p4`, `p4c`, `u2` (B1) and `q3`, `q3b` (B2) now warn. The
  machine copies 1 in each, and `f.time` is 56.
- `q1`, `q2`, `q4`, `r1`, `p4d`, `x3`, `v1`, `v2`, `m1` still have no
  warning, the machine makes no copy, and `f.time` stays low (`q1`: 5).
- `p1`, `p8`, `p8b`, `w1`, `w3` warn again where the machine makes no
  copy (inlined callees): overcharges, the safe direction.
- `Store.step` paths (`s1`): t0 23, t3 28, t4 26, unchanged from the
  first review.

New probes (machine column from the lane binary; all but `z1` make a
real call):

| Probe | Shape | main | lane | Machine | `f.time` main → lane | |
|---|---|---|---|---|---|---|
| `z1` | record passed to an unread parameter in the other arm only | 1 | 1 | 0 | – | overcharge (`held` ignores arms) |
| `z2` | the same, in the change's arm, after the `set` | 1 | 1 | 1 | – | agrees |
| `z3` | the same, before the `set` in the same arm | 1 | 1 | 1 | 59 → 60 | agrees (the machine holds the record through the call, then copies) |
| `z4` | a literal holding the array beside the bare array, plus `cells.size` | 1 | 0 | 0 | 57 → 6 | agrees |
| `z5` | a record literal nested in a literal argument `({ cells, n }, 1)` | 1 | 1 | 0 | – | overcharge (an inner literal gets no `call`) |
| `z6` | held plus mutual recursion: `same` only handed between `ping` and `pong` | 1 | 1 | 1 | 59 → 59 | agrees |
| `z7` | as `z6`, given a literal | 1 | 1 | 1 | – | agrees |
| `z8` | the record bare as a dropped parameter, and in a literal to an unread one of the same call | 1 | 1 | 1 | 56 → 56 | agrees |

Left as nits:

- `held` only records a bare variable (`Term::Var`), not a field passed
  to an unread parameter. Holders are only `let`-bound literals, so I
  found no shape this misses.
- `z1` and `z5` are precision losses, not bugs.
