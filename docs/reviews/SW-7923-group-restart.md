# Review of SW-7923: a group's bodies are checked again when a member is retyped total

Reviewed: `origin/lane/SW-7923` at 7bea9941b6 (base main 0d1f88726a), the
change to `Elaborator::group_checked` in `crates/elab/src/lib.rs`. Reviewer:
Fable, 24 Dec 2026, by probes on the lane's built binary, not by its tests.

## Verdict: merge with follow-ups

No unsoundness, no program that the baseline accepts and the branch refuses,
and no hash that moves was found. Every group the branch newly accepts ran
the same on all five runners and agreed with `byComputing`. Three follow-ups,
none blocking: a default parameter is lost when its function is retyped
total (older than this branch, but the branch lets groups reach it), the
restart is invisible to the retry metrics, and its cost is quadratic in the
size of the group.

## How it was run

- Binary: a copy of
  `.claude/worktrees/SW-7923/target/x86_64-unknown-linux-musl/release/stitchwort`
  taken at 08:30 (`sw-7923`), with the branch's own std
  (`git archive origin/lane/SW-7923 crates/elab/src/std`, fingerprint
  `3a8a14cace2d3512`, the same as the worktree's).
- Baseline: SW-7716's binary (`sw-7716`, base main aedd42a310, with its own
  std). Its change doesn't touch groups or rows, so it stands for main here.
  Plain main's binary (the SW-7611 worktree) didn't exist when it was needed.
- Each probe: `STITCHWORT_JOBS=2 nice -n 19 sw-7923 check --cache-dir C FILE`,
  then `run`, `run --js`, `run --reference`, `run --machine`, `run --native`
  and `test` for the ones that check. One cache folder per binary.
- Probes are in [SW-7923-probes/](SW-7923-probes/); the ones that are meant
  not to check are in `SW-7923-probes/reject/`.

The common header of the probes is the ticket's: `type Job (e: Effects) = |
MkJob (run: () → {Fail | e} Nat)` and `def runJob (job: Job e): {e} Nat :=
Fail.orElse 0 (Job.run job)`; a member "needs its row total" when it calls
`runJob (MkJob f)`.

## (a) Helpers admitted early, and parameter defaults

**A local definition of the earlier member that calls the sibling**
(`a1-local-def.sw`): checks; all runners print `10 3 11`; on the baseline it
is the ticket's `E-NOT-A-FUNCTION`. The lifted helper's body is among
`helpers`, which the `stale` test scans with `bodies`.

**The earlier member's calls inside a `let`-bound `match` and a lambda**
(`a4-let-match-lambda.sw`): checks; all runners print `30 2 31`.

**A default that names a sibling** (`reject/a3-default-calls-sibling.sw`):
can't exist. Both binaries refuse it before any body is checked:

```
[E-MUTUAL-SIGNATURE] Error: `evens`'s default uses `odds`
  Note: a parameter's default is checked from the header, before the body, so it
  can't use the definition, or one defined together with it
```

So a default helper never holds a call of a member, stale or not. The
helpers are made before `bodies_start` is marked, so the rewind keeps them.

**A member with a default that is retyped** (`reject/a2-defaults.sw`): not a
stale call, but finding 1 below: the group is refused with a wrong message.

I found no way to make a helper that the kernel admitted early hold a call of
a sibling without the same call also being reachable from `bodies` or
`helpers`: the restart rewinds the kernel to `bodies_start`
(`keep_nothing_since` then `forget_failed_run`), which drops every early
helper of every earlier member, whether or not it was the stale one. That is
by reading; the probes above are the cases I could build.

## (b) What the restart must undo

| What | Probe | Seen |
|---|---|---|
| A warning in the earlier member's body, checked twice | `b1-warning-once.sw` | each `W-NO-EFFECT` once, in `check` and in `lint` (3 diagnostics, none repeated) |
| An error in a member checked before the restart (`a` fine, `b` wrong, `c` retyped) | `reject/b2-error-in-earlier.sw` | `b`'s two `E-TYPE-MISMATCH` (the second from the other bad branch) and its warning once each; "1 error: in `b`" |
| The retyped member has another error | `reject/b3-error-in-retyped.sw` | its error once; the earlier member's warning once; "1 error: in `odds`", `evens` "needs `odds`" |
| The earlier member checks at first and needs its own row total after the restart | `b4-earlier-needs-total-after-restart.sw` | checks; retyped in turn with no second restart (no body before it); runners print `8 1` |

By reading, not by probe:

- `out.truncate(reported)` drops what the first pass reported for bodies,
  and `self.unit.warnings` isn't touched; the body warnings seen in the
  probes go through `out` and `lambda_warnings`, both reset. I found no
  body warning that is pushed to `unit.warnings` and so would double, but
  didn't search every warning site.
- `total_rows`: now inserted only where a member's body ends `Ok`, from the
  `retyped` list, so a member whose later check fails gets no entry from
  that check. One left over from an earlier pass (member retyped and
  accepted without a restart, then a restart for another member, then it
  fails) stays; the member's kernel type is the total one then too, so the
  entry is true of the statement that callers are "checked assuming".
- Metas, branch errors and the cost-time requests are reset at the top of
  each member's turn, as before.
- The retry counters: see finding 2.

## (c) Can an earlier member meet a different result after the restart?

Yes, by design, in one direction: an earlier member that calls the retyped
one now needs its own row total, fails its first check of the second pass,
and is retyped in turn (b4, and every probe in (d)). Totality spreads to
every member that can reach the one that needed it.

Can a group accepted today be refused, or change hashes? I found none, and
the argument is this. The restart happens only when a member is retyped and
an earlier body names it. On the baseline that group is always refused (the
earlier body's call passes an index the new type doesn't take; every probe
here shows `E-NOT-A-FUNCTION` on the baseline). Without a restart the code
path is the old one, except that `total_rows` is written after the member's
`Ok` instead of straight after the retry; same key, same value.

Hashes compared, `hash-project/` (a function alone that is retyped, one
with a local definition, a group that needs no retyping, a group with
`{Fail | e}` results, two theorems that cite each other, and a second
namespace with `byComputing` theorems about them): `stitchwort hash` gives
the same 24 lines on both binaries (`diff` empty), and both print
`8 10 True 3`.

A false statement about a restarted group is refused
(`reject/f1-false-theorem.sw`: `evens 1 seven = 1`, "left: 8"), and the true
ones are proved by `byComputing` and agree with the runners
(`d2-clauses.sw`: `evens 1 seven = 8`, `evens 1 refuse = 1`).

## (d) Orders, a theorem, clauses, a deferred group

`d1-three-orders.sw`: four groups, all accepted, 4 tests pass, five runners
print the same two lines (`10 5 3 6 6` / `10 12 5 8 10 12 14 7`):

- three members, the first needs the total row (the baseline refuses this
  too: totality spreads back to `a3`, which `a2` has already called);
- three, the middle one needs it;
- four, the second and the fourth need it, the first calls only the fourth
  and the third only the second;
- four, every one needs it, each calls the next.

`d2-clauses.sw`: members defined by clauses, with three `byComputing`
theorems after the group: checks, runners agree.

`d3-theorem-in-group.sw`: a theorem in the cycle (the first member cites it,
its proof calls the member that is retyped): checks, runners print
`10 3 11`. A theorem whose *statement* names a member can't be in the group
on either binary (`E-MUTUAL-SIGNATURE`).

A deferred group: not probed. The loop's condition changed from
`.filter(|_| !deferred)` to `while index < members.len() && !deferred`,
which is the same: no body is checked, nothing is retyped. The hash project
was checked as a project with two namespaces at `STITCHWORT_JOBS=2`.

## (e) Cost

`e-chain.py N which` writes a ring of N functions, each calling the next.
`last`: only the last needs the total row. Each member is retyped in turn
from the last to the first, and each retyping but the last restarts the
group: N−1 restarts, about N²/2 body checks.

| N | `none` (no retyping) | `last` | `all` |
|---|---|---|---|
| 16 | 0.20 s | 0.29 s | 0.28 s |
| 32 | 0.21 s | 0.48 s | 0.47 s |
| 64 | 0.23 s | 1.28 s | 1.40 s |
| 128 | 0.29 s | 4.87 s | |
| 256 | 0.41 s | 24.78 s | |

(Wall time of `check --no-project-cache`, one run each, on a machine with
two build lanes running; 0.20 s of each is the load.) Doubling N multiplies
the time above the load by 4 to 5: quadratic in the bodies checked, a little
worse in all (each retyping also walks every subterm of every body checked
so far for the `stale` test). It ends: a member restarts the group at most
once. Groups of this shape with more than a handful of members are unlikely
in real code; finding 3.

## Findings

### 1. Follow-up: a function with a default parameter loses the default when it is retyped total

> Note, 24 Dec 2026: SW-7969 mended this. The three probes named below now
> check and have moved out of `reject/` to `SW-7923-probes/a5-default-alone.sw`,
> `a6-default-first-member.sw` and `a2-defaults.sw`, with their tests' values
> corrected (they were written when the files didn't check). The review of the
> fix is [SW-7969-defaults-after-retype.md](SW-7969-defaults-after-retype.md).

Not caused by this branch: the baseline does the same for a function alone.
The branch widens it from single functions to groups, which now get this
far.

```
def alone (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => alone k f + 1
```

Both binaries (`reject/a5-default-alone.sw`):

```
[E-TYPE-MISMATCH] Error: type mismatch
 15 │   | Succ k => alone k f + 1
    │               ────┬────
    │                   ╰────── expected `Nat`, but this has type `Nat → {e} Nat`
    │ Note 1: this expression is a function still waiting for `start`
```

and every later use (`alone 3 seven`) fails the same way. The same in a
group whose first member has the default (`reject/a6-default-first-member.sw`,
both binaries) and in the ticket's own shape with a default on each member
(`reject/a2-defaults.sw`: the baseline gives the ticket's
`E-NOT-A-FUNCTION`, the branch this). Without the `runJob` the same
functions check. Presumably `retype_def` or `retype_total` drops what
`param_defaults` recorded for the definition; not traced.

### 2. Follow-up: a restart isn't counted by `STITCHWORT_RETRY_METRICS`

The restart path `continue`s before `retries::fire`. For the four-member
group where every member needs the row, three restarts happen and the trace
says:

```
retries Main.d1, Main.d2, Main.d3, Main.d4: retype_total fires=1 rescues=1 fails=0
```

A retry site for the restart (or a fire on that path) would make the
quadratic cost of finding 3 visible in the metrics.

### 3. Follow-up: quadratic cost in the size of the group

Section (e). A cheaper shape, if it ever matters: when a member is retyped,
retype at once every member that can reach it (they will all need it), then
restart once. Not needed for merging.

## Not checked

- Plain main as the baseline (the binary wasn't built); SW-7716's stood in.
- A deferred group, and the proof-record path (`proof_record_start`), by
  probe.
- A group "joined only by a guess at what a dot call means"
  (`define_reference_groups`): whether such a group, accepted today with one
  member retyped, can take the restart path and change its hashes. By the
  argument in (c) it would have been refused, but I built no such group.
- `check --index`, the language server's navigation and goal records after a
  restart (whether the first pass's records for the earlier bodies are
  flushed twice).
- Every warning site, for one that reaches `unit.warnings` from a body.
- `--native --optimize`, the lane's own test and snapshot, and any test
  suite.
