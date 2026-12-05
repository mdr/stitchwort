# SW-6111 lazy natives, stages 1 and 2: review

Branch lane/SW-6111 (3dffc5679 stage 1, 66d92762a stage 2). Paper review: nothing built or run.

Verdict: merge after fixes (F1 before merge; F2-F4 may follow).

## Findings

| # | Kind | Severity | Confidence | Where |
|---|---|---|---|---|
| F1 | crash/resource | medium | medium-high | crates/core/src/value.rs:1470-1476 |
| F2 | determinism (docs claim too strong) | low | high | value.rs:4391-4396, 4423-4436; docs/core.md:292 |
| F3 | unifier behaviour (more solutions committed) | low | medium | crates/elab/src/unify.rs:2364; native.rs:697 |
| F4 | test gap | low | high | crates/core/tests/it/glue.rs |

### F1. def_matches_at_once and matches_at_once recurse on the Rust stack with no guard
value.rs:1470-1476: for a native's call in matched position, def_matches_at_once calls matches_at_once,
which (1441-1443) calls def_matches_at_once for each call call_in_number finds. Neither calls
Budget::nesting (budget.rs:1273). On main the same branch only called force (the machine, heap frames).

Scenario: `go k acc = case k of Zero => acc | Succ k' => go k' (f (1 + acc))`, `f` matching on its
argument. Forcing `go 200000 (f x)` is a tail loop (no frames kept) and returns
`f (1 + f (1 + ... f x))`, 200,000 deep and all unforced: `1 + acc` is now a lazy call because `acc`
is a call (lazy_native, value.rs:4403), where main ran the native and forced `acc` each turn. Reading
it back folded (visit, value.rs:5623; also rename_in unify.rs:4320, eta_fields 4197) calls
matches_at_once(f) -> def_matches_at_once -> matches_at_once(add) -> def_matches_at_once(f) ...,
two Rust frames a level, before anything returns: a stack overflow (abort), not a limit error (D2543).
This is the SW-5120 shape with a native between the definitions.

Fix (S): one work list for both: in def_matches_at_once, treat a native's call in matched position by
pushing its number calls (call_in_number of each argument) onto a list of calls that must each match
at once, then force it; or, at the least, `g.machine.budget.nesting("matches_at_once")?` in the
recursion. Test: glue.rs beside the SW-5120 test, 200,000 alternations.

### F2. "Depends only on how its arguments were built" leaves out solved unknowns
call_in_number follows solved unknowns (force_solved, value.rs:4425, 4429, 4431). So in the
elaborator, `?m + 1` evaluated before `?m := f x` is `Succ ?m` (NatAdd), and after it is the call
`Nat.add ?m 1`; read back folded they are `Succ (f x)` and `f x + 1`. Both are the same number and
every reader forces, so nothing accepted changes; the term written depends on when in the
elaboration it was evaluated. That is deterministic for a given source (no cache state is read: the
unfolding is not consulted, and kept types are evaluated by the kernel with no unknowns), so fresh
and replayed checks agree. A solution taken back leaves `Call(add, [?m, 1])` with `?m` unsolved:
forced, the native runs on the unsolved `?m` (kept unfolding refused by epoch, Kept::fits value.rs:334);
read back, matches_at_once finds no call (value.rs:1448-1453) and writes the unfolding, `Succ ?m`,
as a fresh evaluation does. Fix (S, docs): say "and on which unknowns are solved when it is evaluated"
in lazy_native's doc and docs/core.md:292.

### F3. Stage 2 commits to more solutions in number positions (the one the lane named)
`Succ (f ?a)` against `Succ (f 3)`: compare forced both; compare_lazily hands the two calls to `same`
(native.rs:697), and the unifier solves `?a := 3` from the arguments (D483). Where `f` ignores its
argument, main left `?a` open and a later `?a =?= 4` succeeded; now it fails. Same policy as every
non-number position (`Cons (f ?a) xs` against `Cons (f 3) xs`), and the kernel checks whatever is
solved, so not unsound. No fix asked; record it as the orchestrator's call or a D question if Matt
should know inference in number positions now guesses as elsewhere.

### F4. Tests
Only one core test changed (glue.rs:304). Nothing pins: a native lazy for a call under `Succ`/a sum
base; matches_at_once for a native (steps at once / doesn't); a definition with a native in matched
position that doesn't step (value.rs:1473 returning false without forcing); Frame::UnfoldedNative
keeping both unfoldings (force outer, then check the inner call's copy is kept); the frame count of
`outer (k+1) x = 1 + outer k x` hitting the depth limit rather than escaping; the unifier cases in F3.

Note on F1's depth: the playground's whole check runs on a 320 KiB stack (comment at unify.rs:4296-4299),
so a nest of about a thousand (`Nat.iterate 2000 (n => f (n + 1)) (g x)`) is likely enough there; estimated
from frame sizes, not measured.

## Checked and sound (by reading)
- Kernel equalities: a native's call is created only in unfold_unless_float (value.rs:4365-4367) and forced by
  force_call (2076-2111) -> unfold_now(.., glue=false) -> from_native: the same run on the same spine as the
  eager path. conv compares calls by arguments first, else unfoldings; native calls with that treatment existed
  on main (GluedNative), including the recompute path when a kept unfolding didn't fit.
- Item 2: UnfoldedNative (2834-2849) and the generic route (Unfolded(outer) -> Force -> Unfolded(inner)) set
  both unfoldings to the same value, only once needs_forcing is false; an opaque/hidden native returns a
  neutral, kept by both. Native Outcome::Again/Succs re-enter with forced bases (native.rs:883-892; AddNat
  reads the number, value.rs:2726), so no loop.
- Item 3: NatAdd bases made by evaluation are still forced non-calls (Add: native.rs:866-870 via view;
  Succs via read_number). `k + call` is still built only by compare_lazily's from_view, now also passed to
  the unifier's assign, where every branch forces or goes through unify (plus_rule_with reads with
  native::view, unify.rs:1572; rename_in falls back to the unfolding, 4322-4325). read_on (4282),
  unforced_number_arg (4657), native_arg (4726), eta_fields (4179) treat any unkept call alike. No native
  returns a record, so CallField never sees one.
- Item 5: looking at every argument only delays; forcing runs the native in its own order.
- Depth limit: UnfoldedNative and NativeArg are both pushed with push (2293), which checks the frame limit
  against the real stack length, so two frames a level reaches the limit later but can't escape it.
- Item 6: compare_lazily never leaves an unknown under an unforced call except in `same` (both sides bare,
  compared as any pair, forced unless one definition's arguments unify) or inside assign's right side.
  Occurs/scope failures on a call's arguments fall back to its unfolding (rename_call returns None).
- docs/core.md:292 matches the code except F2's sentence. No stale glues_native/GluedNative names remain.

## Not verified
- Every reader of values outside value.rs/native.rs/unify.rs that matched an eagerly computed closed result
  without force: on main a native over calls that came to `True` or a number returned it bare
  (the removed GluedNative arm); now it is an unforced call. Sampled check.rs only.
- That the argument-check shortcut (unify.rs:2212, SW-1506) loses nothing for pairs of calls now reached
  through `same` inside another call's arguments: argued from that rule's own invariant, not traced.
- F1's overflow and the snapshot churn: not run.
