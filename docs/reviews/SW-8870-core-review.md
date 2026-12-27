# SW-8870: review of `define_group_or_leave` and `Budget::start_over`

**Mended** in the commit that adds this file, "A refused group is left whole, and the last check
makes no early looks (SW-8870)": F1 (the whole-record form, with the assertion of the last
section), F2 (no looks there; `cases-follows-without-looks.sw` was accepted before the lane and
refused by the reviewed commit), F3 (`docs/core.md`, two tests in core's `groups.rs`), N1 and N2.
N3, N5 and N6 are left as they are. N4: `starts_over` drops `ran_out_in`, `deepest` and
`too_large` (`set_aside` takes them), so only the countdown keeps the first check's.

Reviewed: commit `c6dd5c1895` on `lane/SW-8870`, `git diff d09fa2f5f3 c6dd5c1895 -- crates`.
Paper review, 27 Dec 2026, Fable. Nothing was built or run: every finding is from reading,
and each says whether it is proved by reading or a guess. Line numbers are those of the
reviewed commit.

## Verdict

**Sound.** Nothing that the refused check of the first body does can make the kernel accept a
second body, or a later declaration, that it would otherwise refuse. The second check is the
full `define_group` (types, references, termination), and every kernel table that outlives the
first check is either a function of final declarations and types only, put back, or scoped.

**Not yet complete as "nothing accepted is refused".** Three things should be mended, none
of them a soundness fault:

| # | Finding | Severity |
|---|---|---|
| F1 | With the `reference` feature (every dev and test build), a refusal by `validate_marks` leaves the members **failed**, not pending, under `leave` | should be mended before merging |
| F2 | `cases_followed`'s second check runs with early looks on, and its failure is never started over | should be mended before merging |
| F3 | `docs/core.md` doesn't mention the new entry (D3210) and core has no test of it | should be |
| N1-N6 | notes below | notes |

## 1. Soundness: table by table

The argument has two halves. First, the second check trusts nothing of the first: `admitted`
is set only by an `Ok` of the real check (`lib.rs` 5792), and after a start-over `looks` is
false, so the second body goes to `kernel::define_group` at the group's turn (`lib.rs` 5871)
and is checked whole by `admit_group` (`check.rs` 3536). So only *kernel* state left by the
refused check matters. Second, the kernel's check runs on `&Ev` (`install_group` passes
`&g.ev()` to `bodies`, `check.rs` 3486), so it can change only what is behind a `Cell` or
`RefCell`, plus what `install_group` itself writes through `defs_mut`. All of it, by name:

| State | Keyed by | After a refused `leave` check | Proved? |
|---|---|---|---|
| `Def::arity`, `group`, `transparent` (`check.rs` 3478-3485) | member | put back from `before` (3440-3446) | read |
| `Def::body`, `state`, `lift_leaf`, `bare_lift_leaf`, `recursive` | member | written only on success (3489-3502); but see F1 | read |
| `Def::ty_value` and other definitions' kept types (memo cells in glued calls) | the type | a theorem's type can't mention the theorem or its helpers (a signature refers to final declarations only, core.md 236), so no cell in a value that survives can hold anything of the first body. The cells forced are the same ones a refused check always left for later declarations | read, for the reachability argument; I did not read `value.rs`'s memo cells themselves |
| `EvalCaches::hashes`, `proofless` (`hash.rs` 339-345) | id | filled only for `State::Final` with a body: never, for a member left pending | read |
| `EvalCaches::interfaces` (`hash.rs` 483) | id | hashes the type alone | read |
| `EvalCaches::erasure_defs`, `proof_positions` (`erase.rs` 276, 334) | id | `None` unless final; determined by the type | read |
| `EvalCaches::reliance` (`assumption.rs` 76) | declaration | remembered for final declarations only | read |
| Helpers admitted beside the theorem (pre-admitted, final) and `joined` (left pending) | ids at or above `start` | removed by `keep_nothing_since(start)` then `forget_failed_run` -> `rewind_globals` -> `Kernel::forget_since` (`globals.rs` 986), which cuts the six caches by id (`caches.rs` 41) and the registry and built-ins; the elaborator cuts its own (`forget_numbers_from`, `lib.rs` 2358). The same route `cases_followed` has used since SW-8771 | read |
| `Machine::glue`, `kernel`, `transparent`, erasure | - | put back by `in_kernel_modes` (`machine.rs` 85) and the `_set` guard (`check.rs` 3557), also on an error: the kernel returns, never unwinds | read |
| `Machine::apart_sets` | the set of numbers | only added to; a name never changes meaning | read |
| `Machine::reached`, `cast_answers` | - | per comparison; documented as put back on return | read of the docs, not the code |
| Conversion, evaluation, typing and termination memos | - | there are none that outlive a call: core has no `thread_local` or `static` table (the ones in `value.rs`, `term.rs` are free lists and test counters), `Ctx` is per member, `termination::check_group` takes its members as arguments | read (grep of `thread_local!`/`static` over `crates/core/src`) |
| `Budget` | - | section 4 | read |
| `Def::read` (the check cache's read marks) | reader | the first check's reads stay in the recording: the cache entry depends on more than it needs, never less | read |
| Universe and proof marks | - | part of the term and of `Def::proof` (set from the type at declaration); no table | read |
| The elaborator's `Tables`, caches, opened values | - | not written by the kernel (`Ev::kernel` has no meta store); what elaboration wrote is undone by `set_aside`/`forget_check`/`forget_failed_run`, as for `cases_followed`. And a stale entry could only produce another term for the kernel to check | read |

What is new against a refused cache replay is only that `admit_group` ran. Its effects are
the rows above; none holds a statement that was true only of the first body.

A reference to a member left pending is refused by `admissible` (`check.rs` 5355-5370:
"which isn't finished"), unless it is in the same group, where it never unfolds (`body` is
`None`). So even a member left pending for good could not be used to prove anything.

### F1. `validate_marks` refusing leaves the members failed (should be mended)

`check.rs` 3507-3523: with the `reference` feature and `!trusted`, a refusal by
`reference::validate_marks` sets every member `State::Failed`, `body = None`, and returns
without going through `fail`. Under `leave` that breaks the contract in the doc ("a refusal
leaves every member as it was"): the state is failed, and `arity`, `group`, `transparent`,
`lift_leaf`, `bare_lift_leaf` and `recursive` are the first body's. Until now `leave` implied
`trusted`, which skips this block, so the case is new.

It is reachable without a kernel bug: `validate_marks` "running out of resources there refuses
the group" (`reference.rs` 2466), and it runs under `budget.uncounted`, which puts `exhausted`
back to `None`. Sequence, in any dev or test build: a theorem whose `cases` was proved by an
early look; `define_group_or_leave` passes `admit_group`; `validate_marks` runs out -> members
failed; `starts_over` says yes (looked, not certain, no goals, `start_over` true); the body is
checked again; `define_group` at the group's turn finds the theorem not pending and reports
`E-MALFORMED` "has already been defined" instead of the resource error, for a body that may be
good. If `starts_over` says no, the fall-through `define_group` reports the same wrong error.
Not unsound (failed never becomes final), and release builds don't have the block.

Mend, about ten lines: under `leave`, that block puts the members back instead: `state =
Pending`, `body = None`, `lift_leaf = bare_lift_leaf = false`, `recursive = true`, and the
`before` triple. Simplest is to widen `before` to hold a clone of the whole `Def` record
(`Def: Clone`) and have `fail` and this block both write it back, keeping `read`.

## 2. A pending definition that stays pending

Proved by reading `lib.rs` 5783-5805. After `define_group_or_leave` refuses there are two
ways on, and neither leaves the theorem pending where it wasn't before the lane:

- `starts_over` yes: `continue` with `index = 0`, `looks = false`. The second pass can't set
  `looked` (`first_try`, `cases.rs` 1417, needs `may_look`; `begin` clears `looked`), so it
  ends either in an elaboration error (`bodies.len() < members.len()`, return at 5853: the
  theorem is pending exactly as after any failed body before the lane) or at `define_group`,
  which makes it final or failed.
- `starts_over` no: `bodies.push`, then `define_group` at 5871 checks the same group again
  and fails it for good.

There is no early return between the refusal and those. A reference to a pending definition
from a later declaration is `E-MALFORMED` (above).

Note N1: in the second way the whole kernel check runs twice, and the steps of the first are
still counted, so a refusal can come back as "ran out of steps" instead of the kernel's reason.
It happens only when `starts_over` says no after a kernel refusal: a body with a `?`, or a
deadline or cancellation (then the second returns at once). Keeping `d` and failing the group
without a second check would be tidier; not needed for merging.

## 3. `admitted`

Proved by reading. Looks are made only for `members` of exactly one theorem (`lib.rs` 5624),
which also means not `deferred` in effect (the loop doesn't run when deferred) and never the
`define_reference_groups` branch. For that shape the usual turn is `define_group(bodies)`
with `bodies = [(id, body)] ++ joined`: the early call passes the same members in the same
order through the same wrapper (`define_group_by`: `beta_members::reduce`, `saturate`,
`timed`, the error mapping). Between the early point and the usual one are only
`bodies.push`, `helpers.extend`, the `total_rows` insert for a retyped member, the move of
`lambda_warnings` into `out`, and `unit.module.item = Some(members[0].0)`, which it already
is. None reads the definition's state. Everything else (`bind_local_helpers`,
`after_definition`, warnings, `opaque_unfold`, `local_equations`, `generate_equations`, the
proof record, the check cache's entry) comes after `defined` and sees a final theorem either
way. Retyped rows and defaults' restarts (`continue` at 5740, 5751) happen before the `Ok`
arm, so never with a theorem already final. `keep_nothing_since` isn't called after `admitted`.

Note N2: `Followed::looks` stays true after the loop for the rest of the declaration
(`after_definition`, `local_equations` under a taken `decl`, so not those). I found nothing
there that elaborates a source `cases`; a guess that it is harmless. `begin(false)` after the
loop would make it certain.

## 4. `Budget::start_over`

Proved by reading `budget.rs` 2012-2027 and its one caller, `starts_over`
(`cases_followed.rs` 195), itself called at three places in the body loop (`lib.rs` 5680,
5764, 5795), all at the loop's own level after `in_body_of` or the kernel call has returned.

- **Work pending.** None: every frame of the first check has returned, the transparency guard
  is dropped, and no `tentative`, `limited_words` or attempt is open (`tightened`,
  `read_words_out` are scoped to those). So no deeper frame goes on after a stack report.
- **Hiding a real exhaustion of the stack.** It clears `out_of_stack` for the running
  operation only; the floor is unchanged and saved outer operations are untouched. The second
  check starts from the loop's depth and meets the same floor, so a body that is really too
  deep runs out again and says so. What changes: a first body that ran out of stack (a
  build-dependent event) now gets a second check, where before it ended the declaration. That
  accepts more, never less.
- **Deadline, cancellation.** Refused (`false`) when `exhausted` is one of them; a work cap
  reports as `Deadline`. `cancelled` and `timed_out` are not cleared.
- **Endless.** No: `looks` is a local set false at each start-over and never true again in
  the call, and without `may_look` nothing sets `looked`. At most one start-over per call;
  the retype restarts were already bounded.
- Note N3: `set_apart(total_work - since)` takes up to that many steps off `work`, but steps
  taken in nested operations since `since` (`Budget::apart`, attempts) were never in `work`.
  So the second check can get back more than it used: up to what the operation had taken
  before the body (`W0 + a - min(a + b, W0 + a)`, with `b` the nested steps). The limit is
  only ever more generous, by a bounded amount, and deterministic. Exact would be to record
  `work` in `BodyBefore` and set it back.
- Note N4: `ran_out_in`, `deepest`, `too_large` and the countdown keep the first check's
  values, some naming helper numbers that are reused. Messages only.

## 5. Nothing accepted is refused

### F2. The second check of `cases_followed` looks, and is not started over (should be mended)

Proved by reading that the mechanism has the gap; that a program hits it is a guess.

`cases_followed` (`lib.rs` 5773) runs after the last `starts_over` for an `Err`. Its second
check (`check_again`) does not call `begin`, so `may_look` is still true in it. A `cases` C2
inside a case of a `cases` C1 that ran out in the first check is elaborated for the first
time in the second check (C1 now follows the program and succeeds), so an early look can
prove C2 there although `looked` was false after the first check. If the body then fails for
one of the module's four causes *inside* the second check (a refused split found when the body
is done, `lift.rs` 2790; a `rewrite` with other steps; steps, with the limit at a quarter),
`check_again` returns the first error (`cases_followed.rs` 233-238) and nothing starts over.
Before the lane that second check made no looks and could succeed. (If instead the second
check succeeds and the kernel refuses, 5795 does start over: that half is covered.)

Mend, either: turn looks off for the second check (`looks.set(false)` beside `again.set(true)`,
which makes that check exactly the one before the lane), or call `starts_over` again on its
failure. The first is one line and needs no new reasoning; `said_where`'s check always fails,
so it doesn't matter there.

### Other ways, checked

- A kernel error is never `certain` (`with_certain` has two callers, both in the elaborator:
  `scope.rs` 3822, `check/apply.rs` 1322), so a kernel refusal after a look always starts over
  unless a goal is pending or time is up.
- `goals.pending` is this body's: `clear_metas` flushes it at the top of each body
  (`lib.rs` 5650 -> 2430).
- Note N5: a body with a `?` and a look that then fails is not started over (deliberate, the
  module says so). Such a theorem was not accepted before either, but it showed its goals and
  now can show an error. Worth a line in the ticket; a guess that it is rare.
- Note N6: the other body routes (`definition`, `lib.rs` 4211; the group at 4270;
  `broken_body`, 5234) don't call `before_body`. `Decl::reset` in `glued` (2081) makes `looks`
  false at each declaration, and `leftover` panics at a mark otherwise, so they never look.
  Read, not run.
- With `looked` false after the first check, the first check differs from the one before the
  lane only in `inside_early`'s failed attempt, which puts back what it noted and sets its
  steps apart (`cases.rs` 1492-1496). I did not review `cases.rs` beyond that; it is outside
  the kernel's interface.

### F3. The spec and tests (should be)

`docs/core.md` "Definitions are admitted in groups" (line 150 on) names `define_group` and
what a refusal does; the new entry and "a refusal leaves the members pending, what is accepted
is the same" are not there (D3210 asks for it in the same lane). And the diff has no core test
of `define_group_or_leave`. Suggested, in core's `it`: refuse a group three ways (ill-typed
body, a body that doesn't terminate, out of steps), then (a) every field of each member but
`read` equals a clone taken before, (b) `define_group` with a good body is accepted and its
hash equals a fresh kernel's, (c) a later declaration that refers to the pending member is
`E-MALFORMED`. Test (a), run with the `reference` feature and a `validate_marks` refusal,
fails today (F1).

## A safer form?

Checking the early proof in a copy of the group (a scratch definition of the same type above
`start`) would make the kernel untouched by construction, but the real theorem would then be
checked a second time on success, doubling the kernel's time for every theorem that looks.
Not worth it: the present form writes three fields and puts them back. The cheap hardening is
F1's mend in its whole-record form (snapshot the `Def`, write it back on every refusal under
`leave`), plus, in `reference` builds, an assertion after a `leave` refusal that
`Kernel::derived_state_since`-style counts for the members' own ids are zero (no content
hash, proofless hash or reliance entry for a pending member).
