# SW-7233: review of shared `DataArgs` and the same-allocation shortcut

Fable, 18 Dec 2026. Reviewed: `lane/SW-7233` at `79c6acff0b` (stage 1 of
[../proposals/shared-term-walks.md](../proposals/shared-term-walks.md)),
by reading the diff and the code around it in `crates/core/src/value.rs`,
`check.rs`, `reference.rs` and the elaborator's call sites.

## Verdict: merge

No soundness problem found. The shortcut answers "equal" only for a value
compared with itself at one level in one evaluator state, which is
reflexivity; nothing reachable from a shared argument sequence can be
changed after it is built; the bounded free and the test switch both cover
the new representation. The findings below are one small test gap worth
closing (F1, can follow the merge) and notes.

## What was checked

1. **Same allocation implies convertible, in every context `conv` runs.**
   - `conv_step` compares one pair at one `level` under one `Ev`
     (`ConvTask::Values(level, x, y)`); there is no pair whose two sides
     sit at different depths. Values name variables by level (absolute),
     and nothing shifts or renames a value in place, so one allocation read
     twice at one level means one thing. A fresh variable made for a binder
     (`Value::var_marked(level, …)`) is the same on both sides.
   - Metavariables: core `conv` only reads solutions (`Metas` has
     `solution`, `epoch`, `placeholder`; no assignment). Skipping the walk
     skips forcing solved unknowns inside the arguments, which changes no
     answer: both sides are the same unknowns with the same solutions. The
     elaborator's unifier (`crates/elab/src/unify/structure.rs:232`) is not
     changed: its `Data` arm still walks, so no assignment or postponed
     constraint is skipped. It reaches the new code only through
     `same_value` (`identical`), which already answered "alike" for a
     value against its copy, by walking.
   - Glued or not, erasing or not: these are modes of the `Ev`, the same
     for both sides. A call's kept unfolding (`Unfolding::kept`, the one
     `RefCell` inside a value) was already shared between a value and its
     copy before this change (a `Value::Call` clone clones the `Rc`), and
     is guarded by `Kept::fits`.
   - Proof marks and rule I: the arguments are the same objects, so the
     same marks; the proof-parameter skip in the `Data` arm is a subset of
     what the shortcut skips.
   - Eta: not reachable from `Data` against `Data`.
   - The type test comes first (`d1 != d2 || a1.len() != a2.len()`), which
     matters because every type with no arguments now shares one empty
     sequence: `Nat` against `Bool` is still unequal. `identical` returns
     `d1 == d2 && a1.len() == a2.len()` whether or not it skipped.
   - The only verdicts that can differ from the walk are "equal" where the
     walk of a value against itself would say "different" or fail: a
     resumption inside the arguments (never reaches the checker), or a
     comparison that runs out of budget. "Equal" is the true answer in
     both, and the closure shortcut (`same_closure`) already behaves so.

2. **No mutation after construction.** No `unsafe` near values (only
   `env_flag.rs` in the crate). `Rc::get_mut` appears at `value.rs:132`
   (`Shared` free), `:158` (`DataArgs::take`) and `:1167` (`take_apart`):
   each succeeds only for the last reference. `Rc::make_mut` at `:821`
   (`Spine::push`) copies when shared. Interior mutability reachable from
   a `Value`: only `Unfolding::kept` (above); `step::Capture` has none.
   `DataArgs` no longer has `DerefMut`, so the compiler rejects any in-place
   change of arguments.

3. **Former in-place sites.** `check.rs:1450` (`params.to_vec()`, then
   pushes), `check.rs:1615` and `elab/src/lib.rs:6664` (`into_vec()`, then
   `truncate` and pushes), `elab/src/effects.rs:4716` (a borrow only):
   each builds the same environment as before. `into_vec` moves when the
   arguments are unshared and copies otherwise; either way the other
   holders see nothing. No other site: dropping `DerefMut` and changing
   `Deref`'s target to `[Value]` makes any missed one a compile error
   (that is how `js/src/exports.rs` was found).

4. **Freeing.** `DataArgs` now frees through `Values::drop`: last reference
   and non-empty goes to `drop_nested` (counted to `NESTING_LIMIT`, then
   `free_iteratively`); `detach`'s `Data` arm swaps in the empty sequence
   and calls `take_apart`, which moves the values out only for the last
   reference and otherwise drops the reference. A shared chain is a
   count decrement at the first shared link. All safe code, so no double
   free is possible. `take` leaves the shared empty sequence behind, whose
   drop returns at once. See the test results below.

5. **The test switch.** The conversion shortcut is `a1.ptr_eq(a2) &&
   !shortcuts_disabled()`, so `set_shortcuts_disabled(true)` restores the
   walk; the with/without tests (`conv_both`, `kernel.rs:1858`, the
   driver's `conv_shortcut`, `proof_equivalence`, `proof_masks`,
   `division`) compare against the slow path. The skip inside `identical`
   is not behind the switch, correctly: `alike_values` is a result, not a
   shortcut, and for it the skip changes no answer (same allocation is
   alike by every clause of `same_layer`); `same_value` and `same_closure`
   are switched off one level up, as before.

6. **Reference evaluator.** `reference.rs` has its own `conv_in`, with no
   address test, and builds `Data` values through `.into()`; it calls
   nothing changed here that evaluates. Unaffected and still independent.

7. **`check_levels`** (test-only) now walks a `Data`'s arguments once by
   address, as for constructor fields. Everything on its work list is a
   part of the two values it was given, which stay alive, so no address is
   reused during the walk. The shared empty sequence's data pointer is one
   past its allocation; every other address in `seen` is an `Rc`'s data
   pointer, 16 bytes into its own allocation, so it cannot collide.

## Findings

**F1 (low, test gap).** The new test,
`a_copied_type_value_is_compared_by_its_shared_arguments`, checks the
verdicts with and without the shortcut (`conv_both` asserts they agree),
that a copy costs under 10 steps and the walk over 5,000, and that chains
built apart or differing at the leaf are still walked. That is the right
shape. It does not cover:

- two different types over one argument sequence. Today that needs the
  shared empty sequence (`Nat` against `Bool`), which countless other
  tests hit, but the ordering "type first, then address" is the one line
  the soundness of the shortcut rests on, and a later edit could swap
  it. One assertion: `conv` and `same_value` of `Data(d1, args.clone())`
  against `Data(d2, args)` are false.
- the reference conversion: `conv_everywhere` (which also asks
  `reference::conv`, both orders) on the copy would tie the shortcut to
  the independent evaluator, not only to the machine with shortcuts off.
- `DataArgs::take` on shared arguments: that the other holder still reads
  the original values afterwards. Guaranteed by `Rc::get_mut`, so this
  only guards a future rewrite of `take`.

- freeing a deep chain that was shared: build it, clone the top, drop one
  holder then the other on the small stack (`drops_on_a_small_stack`).
  By reading, the first drop is a count decrement and the second is the
  unshared case, which is tested.

Suggested as a small follow-up ticket; none blocks the merge.

**F2 (note, diagnostics only).** A skipped walk records no rule-I counts
(`proof_counts`, `STITCHWORT_PROOF_COUNTS=1`) for the pairs inside shared
arguments, and the `reference`-feature tripwire in `by_rule_i` (the kernel
comparing a proof with data) does not look inside them. Neither can fire
differently on a value against itself; the counts table will read a
little lower than before for the same input. No action.

**F3 (note, resource verdicts).** Comparisons that used to run out of
budget walking a long type against its copy now succeed. That is the
point of the change and only ever turns `E-RESOURCE` into acceptance of a
true equality; mentioned because the lane's "steps unchanged" is measured
on the probes and the benchmark, not a guarantee for every input
(`identical_within` and `conv` both charge per pair walked).

**F4 (note, performance follow-ups, not this ticket).** Two walks still
take a shared chain link by link: the shape hash (`value.rs:9079` pushes
each argument as `Part::Value`, where constructor fields go through
`Part::Fields` and are remembered by address), and the elaborator's
unifier's `Data` arm (`unify/structure.rs:232`). If stage 2's profile
shows either, the unifier one needs its own review: there a skipped walk
must be shown to skip no assignment (it does not, for a value against
itself, but the argument belongs with that change).

## Tests run for this review

In the lane's worktree, one command:

```
task test:one -- -E 'package(stitchwort-core) & (test(/freeing_/) | test(a_copied_type_value_is_compared_by_its_shared_arguments))'
```

10 of 10 passed, among them `freeing_deep_data_arguments_does_not_overflow_the_stack`
(a million levels on a 256 KiB stack) and
`freeing_a_moderately_deep_value_takes_little_stack` (1,000 levels on
16 KiB), which both free `Data` chains through the new path. Both chains
are unshared; a chain with a second holder is not tested (F1).
