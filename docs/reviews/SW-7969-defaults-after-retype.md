# Review of SW-7969 and SW-7994: defaults after a function is retyped total, and dot calls that leave a default out

Reviewed: `origin/lane/SW-7969` at 09ad316d88: 786d815ea2 (SW-7969,
`defaults.rs` and `group_checked`) and 09ad316d88 (SW-7994, `dot_performs` in
`effects.rs`). Reviewer: Fable, 24 Dec 2026, 10:27 to 10:50, by probes on the
three kept binaries, not by the lane's tests.

## Verdicts

**SW-7969: merge with follow-ups.** Nothing the unfixed compiler accepts is
refused, the one hash that moves is the one announced (shape i), every
warning appears once on both of its restart paths, and what it newly accepts
runs the same on four runners and agrees with `byComputing`.

**SW-7994: merge with follow-ups, and one thing to know first.** Nothing
accepted is refused and no false theorem checks. But it moves more than the
one shape announced (shape ii): every dot call that leaves a trailing default
out and that the unfixed compiler accepted gets a new term (section "What
moves"). And for one of them the program's behaviour changes: written as a
line of a block, `box.check` (default left out) **was silently not run** by
the unfixed compiler, with no warning; now it runs, as `Box.check box` always
did. That is the fix working, and the old behaviour is a bug that is on main
today, but it is a change in what an accepted program does, not only in its
hash.

No must-fix for either. One finding is a silent loss of a warning that is
already on main from SW-7923 (finding 1); this branch neither causes it nor
makes it worse, and mends half of it.

## How it was run

- Binaries, copied to my own folder at 10:27: `before` (unfixed, with
  SW-7923), `mid` (SW-7969 only), `final` (both). Each with `--std-dir` on
  this worktree's `crates/elab/src/std` and its own `--cache-dir`,
  `STITCHWORT_JOBS=2 nice -n 19`.
- Probes: [SW-7969-probes/](SW-7969-probes/); those meant not to check are
  in `reject/`. The common header is SW-7923's (`runJob (MkJob f)` makes a
  function need its row total).

## (a) Nothing accepted on `before` is refused on `final`

**A project the unfixed compiler accepts** (`kept-project/`,
`Probe.Kept`, 65 hash lines): a retyped function whose every call gives the
default; one nothing calls, with a default built from an earlier default; a
retyped function without defaults; not-retyped functions that leave defaults
out (recursive, mutual, a default from earlier parameters, a default with
the row variable in its type, a default in the middle before a required
parameter, a `decreasing` one); methods by dot with every default given,
through pipes, as method values, as a partial application; all of them under
a handler; two `byComputing` theorems. `check` passes on `before` and on
`final`, and `stitchwort hash` gives **identical lines for all of
`Probe.Kept`** on the two.

**Dot calls with a default left out, in 23 positions** (`e1-positions.sw`):
`before` refuses 16 of them (the last line of a function, a field of the
result, a tuple, a list, a record field, an `if` condition, a `match`
scrutinee, an interpolation, a typed `let`, a thunk under `Fail.orElse`, a
comparison, a pipe, an argument); `mid` the same 16; `final` refuses none.
Every one `before` accepted, `final` accepts.

**What the fixes newly accept** (`a1-shapes.sw`, `a2-rows.sw`,
`a3-groups.sw`, `a4-methods.sw`, `d1-dot-calls.sw`; `before` gives 15, 8, 11,
3 and 2 errors, `mid` none in the first four, `final` none): a function
alone, one that isn't recursive, a default from an earlier parameter, from
two, a default before a required parameter, a call under a handler, partial
applications kept as values (`alone (start := 10)`, a lambda), defaults with
the row in their types, two row variables, groups (below), methods by dot,
by name and through `|>`. Their 20 tests pass, and `run`, `run --js`,
`run --reference` and `run --native` print the same for each file. Five
`byComputing` theorems about them check; three false ones are refused
(`reject/f1-false.sw`: a default ignored, a default that makes no
difference, a bump that doesn't bump).

**`decreasing`** (`reject/a5-decreasing.sw`, `reject/a6-decreasing-total.sw`):
the same on `before` and `final`, both refusals; findings 2 and 3.

## (b) Helpers and the defaults table after the restart

`a3-groups.sw` has: two members each with a default, the later retyped; a
group where one member has no row variable and is never retyped while the
other two are, each with defaults (one from its own parameter, one with two
defaults); three members where only the last runs the job, so each is
retyped on a later restart than the one before. `a2-rows.sw` has a default
whose type has the row, one that captures a parameter whose type has it,
and two row variables. All check and run the same everywhere. The helpers'
types on `final` (`dev term --type`):

```
Main.capturing.again%default   [e: Effects] → (() → {Fail | e} Nat) → () → {Fail | e} Nat
Main.withCallback.extra%default [e: Effects] → () → {e} Nat
Main.twoRows.start%default     Nat
Main.fixed.bonus%default       Nat            (never retyped)
Main.left.start%default        Nat → Nat      (captures n)
Main.p2.b%default              Nat → Nat
```

each matching its owner's type as retyped, and every call that leaves the
default out is one the kernel checked. By reading: the restart for defaults
fires when a member that has an entry in `param_defaults` is first retyped;
it rewinds to before the first helper, and makes every member's helpers
again with `total` set for exactly the members retyped so far, so a member
not retyped keeps the reading it had. I found no way to leave a helper made
against one reading beside a table made against the other.

## (c) Warnings across a restart

A `W-NO-EFFECT` in each default's value (`(start: Nat := (n + 1; 1))`) and
one in each body; `lint` gives the same counts as `check`.

| Probe | Restart | `before` | `final` |
|---|---|---|---|
| `c1-warn-no-restart.sw` (two members, none retyped) | none | 4 warnings | the same 4 |
| `c5-warn-alone-no-retype.sw` | none | 2 | the same 2 |
| `c4-warn-alone.sw` (alone, retyped) | for defaults | refused | 2: the default's and the body's, once each |
| `c3-warn-defaults-restart.sw` (both members have a default, the later retyped) | for defaults | refused | 4, once each (`mid` too) |
| `c2-warn-stale-restart.sw` (only the earlier member has a default; it is retyped in turn) | stale caller, then defaults | refused | 3, once each |
| `c6-warn-stale-only.sw` (the member with the default has no row variable; the retyped ones have no defaults) | stale caller only | **3 of 4: the default's is missing** | **the same 3 of 4** |
| `c7-warn-same-no-restart.sw` (c6 without the job) | none | 4 | 4 |

So: on the restart for defaults (SW-7969's own) nothing is lost or doubled.
On a restart for a stale caller alone, the warning raised while the default
helper was made is lost, on `before` and on `final` alike: finding 1.

## (d) Calls that really are partial

`d1-dot-calls.sw` and `dots-project/`: `box.twice` with its required
argument missing, `box.plain` (no defaults), `box.mid` (a default in the
middle, the required parameter after it missing), `box.mid (scale := 5)`,
`boxes.map (.plain) ++ boxes.map (.mid)` and `let later := box.twice` are
each a function value on both binaries, with the **same hash** on `before`
and `final`, and applied later give the right numbers on every runner.
`box.staged` (a default, result a function that returns a computation)
performs its first stage and binds the function; `box.mid seven` is a whole
call. A method whose default comes before the receiver's parameter is
`E-DOT-NO-RECEIVER` on both (`reject/e4-default-before-receiver.sw`). For a
function with no defaults the code path is the old one: the count of
explicit arguments is the same expression `call_performs` used.

## What moves

`stitchwort hash` on `before` and `final`, same project, same std:

- **`kept-project/`**: of 72 lines, two differ, both announced:
  `Probe.Moves.capturing.again%default` (shape i: its type loses `[div:
  Effect.Divergence]`; `capturing` itself and its caller keep their hashes)
  and `Probe.Moves.byDot` (shape ii).
- **`dots-project/`**: of 50 lines, seven differ, all dot calls that leave a
  trailing default out and that `before` accepted:

| Definition | Shape | Same result when run? |
|---|---|---|
| `pairLet` | `let pair := box.twice seven`, used by fields (shape ii) | yes |
| `plainLet` | `let next := box.bump`, then `next.n` | yes |
| `midWhole` | `let m := box.mid seven` | yes |
| `stagedLet` | `let stage := box.staged`, then `stage 1` | yes |
| `inLambda` | `boxes.map (b => b.bump)` | yes |
| `section` | `boxes.map (.bump)` | yes |
| `asLine` | `box.bump` as a line of a block | **no: see below** |

  The rest (every default given, pure methods with defaults, the partial
  values of (d)) keep their hashes.

**The block line** (`e2-line-runs.sw`):

```
def byDot (box: Box): {Fail} Nat :=
  box.check          -- def Box.check (box: Box) (limit: Nat := 0): {Fail} ()
  box.n
```

| | `box.say` line prints | `byDot { n = 5 }` under `orElse 99` | `byName` (`Box.check box`) |
|---|---|---|---|
| `before` | nothing | 5 | 99 |
| `final` | `box 5` | 99 | 99 |

On `before` the line is dropped with no `W-NO-EFFECT`, and `lint` even hints
that `Fail` is never performed in such a function. The three runners agree
with each other on each binary. So on main today a method call that leaves
its default out, written for its effect, doesn't happen; SW-7994 makes it
happen.

Whether each moved term is exactly its by-name twin's: the lane's snapshot
shows it for the tuple-pattern form (`byName` and `byDot` have one hash). For
`inLambda` the raw terms are the same once positions are removed
(`e3-by-name-twins.sw`); for `plainLet`, `pairLet` and `asLine` they differ
by 26 characters of raw text each, which looks like one position wrapper,
but I did not confirm it with a hash.

## Findings

### 1. Follow-up (SW-7923's, on main today): a warning in a default's value is lost when the group restarts for a stale caller

`c6-warn-stale-only.sw`:

```
def fixed (n: Nat) (bonus: Nat := (n + 1; 100)): Nat := match n with
  | 0 => bonus
  | Succ k => left k seven + 1

def left (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k => right k f + fixed k

def right (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => left k f + 1
```

`W-NO-EFFECT` at `n + 1` in the default is not reported, on `before` or
`final`; with `| 0 => 5` in `right` (no retyping, `c7`) it is. The helpers'
warnings wait in `attempt.lambda_warnings` and reach `out` after the first
body, past `reported`; the stale-caller restart truncates `out` to
`reported`, takes `lambda_warnings`, and doesn't make the helpers again. The
restart for defaults does make them again, which is why SW-7969's own path
is right. A fix: move the helpers' warnings into `out` straight after
`group_defaults`, before `reported` is read (and on the restart for
defaults truncate to the length before them). My review of SW-7923 missed
this: its warning probes had no defaults.

### 2. Follow-up (older): a `decreasing` function's own call can't leave a default out

`reject/a5-decreasing.sw`, the same on `before` and `final`:

```
def plain (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {Fail | e} Nat
    decreasing n
:=
  if h: n == 0 then f () + start else plain (n - 1) f + 1
```

"expected `Nat`, but this has type `Nat → [auto decreasing: n - 1 < n] →
{Fail | e} Nat` … still waiting for `start`". With `(start := start)` it
checks (it is in `kept-project`). The same family as SW-7969: the table's
positions against a type with one more parameter.

### 3. Follow-up (older, known to the author): a `decreasing` function can't be given a total row

`reject/a6-decreasing-total.sw`: with or without a default, `runJob (MkJob
f)` in a `decreasing` function is "expected `() → {Fail | _e} Nat`, but this
has type `() → {Fail | e} Nat`" on both binaries. `decreasing_group` has no
retype path, so SW-7969 has nothing to keep there.

### 4. For the record: SW-7994's commit message names one moved shape; there are seven kinds

Section "What moves". The message should say that any accepted dot call
that leaves a trailing default out is elaborated anew, and that as a block
line it now runs where it didn't. Worth a line in the work log in those
words, since it is a behaviour change on purpose.

## Not checked

- Hash equality of the moved `let` forms with their by-name twins (above).
- `--native --optimize`, `build`, the language server, `check --index`.
- The lane's own examples and snapshots beyond checking the two examples on
  each binary; no test suite.
- A deferred group, the proof-record path, and a library file with these
  shapes (`check --std`).
- Local methods and extension methods with defaults (`dot::helper`'s path),
  and a dot call on a record field that holds a function.
- Whether any std, `aoc/` or `games/rogue` code has a dot call that leaves a
  default out as a block line, which would now start to run: worth a grep
  by whoever merges, or the rolling check's output will say.
- Costs: the restart for defaults adds one more pass over the group for
  each retyped member that has defaults, on top of SW-7923's (quadratic in
  the group's size, as before).
