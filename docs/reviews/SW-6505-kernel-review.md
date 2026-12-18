# SW-6505 kernel review: a definition applied to several arguments is one call

Reviewer: Fable, 18 Dec 2026. Commit reviewed: `15ea879a7a` on `lane/SW-6505`
(`crates/core/src/value.rs`: `def_call`, `def_call_args`, `Frame::DefCallArg`;
`docs/core.md`, "A call is one application").

## Verdict

**Merge.** I found no change in values, read-backs, hashes, messages or
evaluation order, by reading the code or by probing. Two small follow-ups are
listed below; neither blocks the merge.

## Why the change is equivalent

The old path for `d a1 … an` (head a definition, `n` no more than its arity)
did this, innermost application first: take `d` as the neutral `d` with no
arguments, then for each argument in order evaluate it (or take it at once if
it is quick, or replace it with the erased placeholder), push it onto the
neutral's spine, and run `Control::Unfold(d, spine)`. The new path does the
same pushes in the same order and runs `Unfold` once, with the full spine. So
the two agree if these four things hold. Each does.

1. **An `Unfold` with fewer arguments than the arity returns the neutral call
   and does nothing else.** `unfold_now` (value.rs:4757): hidden-opaque and
   frozen definitions return the neutral at any length; `erases_result` only
   fires at `spine.len() == arity`; `float::run` returns `None` unless
   `spine.len()` is the native's arity; `unfold_unless_float` runs a number
   native only at `op.arity() == spine.len()`; `case_tree` runs only at
   `def.arity == spine.len()`. Natives' arities equal their definitions':
   registration refuses anything else (`native.rs:463`, `float.rs:685`). No
   budget, profile or "reached" note is taken on these paths, only the step.
2. **The head is the plain neutral.** The old `quick` on `Term::Def` gave
   something else in four cases: an erased proof (`erases_proof`), an arity-0
   definition, and a bodiless assumption (erased, or `Unreachable` in a
   running program). `def_call` returns `None` for all four (`erases_proof`,
   `count > arity`, `assumption && body_seen.is_none()`), so they take the
   old path unchanged.
3. **Erased arguments.** Old: while erasing, a non-quick argument whose
   parameter is erased (`erased_arg`: index = number of applications below
   it) is not evaluated; a quick one is passed as it is. New
   (`def_call_args`): quick first, then the same test with index
   `call.spine.len()`, which is the same number. So no argument is evaluated
   now that wasn't before, and none is skipped that was evaluated before.
4. **Order and strictness.** Both are strict, left to right. The machine
   never left an argument lazy or as a thunk on the old path (only glued
   *calls* are lazy, and those are made by the final `Unfold`, which is
   unchanged). An argument that fails or runs out of resources does so at
   the same point relative to the other arguments; the probe below confirms
   which of two failing arguments is reported.

The rest follows: the final `Unfold` is the one the last `apply_step` issued
before, with an equal spine, so glued calls, folded dictionaries, `Quot.lift`
leaves, lazy natives and float operations see exactly what they saw. The
frame is popped before the `Unfold`, so tail calls keep their depth.
Conversion never sees how a call was built. Over-application (`count >
arity`) and calls of more than eight arguments fall back: the inner
application of up to eight (or the arity) is taken as one call and the rest
applied one at a time.

## Findings

None of severity. Two notes, lowest first.

**N1 (doc, trivial).** `docs/core.md`'s bullet is accurate, with one omission:
it says "two or more arguments, no more than its arity" and doesn't mention
the cap of eight (`DEF_CALL_MAX`). A ten-argument call is the first eight as
one call, then two single applications. Suggested wording: "…applied to two
or more arguments, no more than its arity (at most eight at once; a longer
call takes its first eight this way)". Probe: `ten` in `a.sw` and `f.sw`
below, same results on both binaries.

**N2 (robustness, low).** Point 1 rests on natives having their definition's
arity, which is checked where natives are registered, far from `def_call`.
If that check were ever relaxed (a native of arity 2 on a definition of
arity 3), the old path would run the native at two arguments and the new one
would skip it and run the case tree at three: same meaning, but different
stuck forms (`x + 1` as `Succ x` or not). A sentence in `def_call`'s doc
naming the two checks (`native.rs` "`def.arity != native.arity()`",
`float.rs` "its arity isn't the native's") would keep that visible. There is
also no kernel-level test aimed at `def_call`'s edges (eight against nine
arguments; an erased parameter's non-quick argument while a program runs);
the corpus and my probes cover them, a small `crates/core/tests/it` test
would pin them.

**Residual, accepted by policy (D3447), not a defect.** Fewer steps and
frames can change any outcome that is decided by a budget. Besides plain
resource errors, the tree has capped trials whose fallback depends on
running out: `attempt`/`start_attempt` (about 9 uses in core, 27 in the
elaborator), and the kernel's `unless_out_of_frames` for a `Refl` body's type
(`check.rs:3458`), whose stated invariant is that the unglued and glued
routes agree where both finish. A trial that used to run out and fall back
may now succeed. In the kernel that only moves where a check runs out; in
the elaborator it could in principle pick a different, equally checked term
and so a different hash. The lane's `hash_stability` run moved none (21/21),
and every probe's `check --index` output was byte-identical on both
binaries.

## What I ran

On the branch (worktree `.claude/worktrees/SW-6505`), one at a time, two
threads, `nice -n 15`:

| Test | Result |
|---|---|
| `package(stitchwort-cli) & binary(running) & test(/examples::soundness/)` | 1 passed (1.4 s) |
| `… test(/examples::rejected_examples_fail_for_the_expected_reason$/)` | 1 passed (39.8 s) |
| `package(stitchwort-core) & binary(it)` | 518 passed (5.6 s) |

Probes, each run with the branch's release binary (built 16:30, after
value.rs's last edit at 16:21) and main's (built 16:38, which also has two
elaborator commits the branch lacks: SW-7223 and SW-7225), both
with the branch's std, outputs compared with `diff`. Modes: `check
--no-cache`, `check --no-cache --index -` (hashes), `run --reference` (the
kernel's machine with erasure), `run --machine`, and `test` where there are
tests. Files are in the scratch folder `review-6505/p/`.

| Probe | What it attacks | Result |
|---|---|---|
| `a.sw` | arities 2, 3, 8, 9, 10; partial application then completion; a type with more arguments than the body's lambdas (`late`); an arity-0 alias; stuck arguments under conversion; number natives and `List.map`/`foldLeft` | identical in all modes (see F1 for the one line that panics on both) |
| `b.sw` | proof parameters between data parameters with non-quick proofs; a computed type argument; a theorem applied to computed arguments as an argument; an opaque definition (folded, and opened with `unfolding`); instance dictionaries applied to dictionaries | identical |
| `c.sw` | seven failing theorems and an open goal: the messages read goals back folded and unfolded | identical text |
| `d.sw` | recursion to depth 2,000 … 2,000,000, in the body and inside a non-quick argument | same verdicts; `d4` fails with the same `E-RESOURCE` (recursed too deeply, unfolding `nest`) on both. The only difference: main prints two "still checking … over 250,000,000 evaluation steps" notes that the branch doesn't reach |
| `e.sw` | `{Fail}` through `List.map`; an argument that fails in a position the body never reads (still fails, on both); two failing arguments (the first is reported, on both); floats, text and `Int` in proofs; tests | identical |
| `f.sw` | an open goal's assumption with two parameters (checked, and reached in a run: same `E-UNREACHABLE`); type-valued and proof-valued definitions as arguments; `let`-bound partial applications; a 9-of-10 partial application mapped over a list; a variable head; a head that is an `if` | identical |
| std `Omega` (`check --std --no-cache --warnings`) | the ticket's own case | identical output |

## Is `docs/core.md`'s bullet accurate?

Yes, apart from N1 (the cap of eight). "Evaluated in order, as the nested
applications would be", "unfolded once", "with too few arguments nothing
unfolds", and "values, conversion and read-back are unchanged; only the
steps and frames are fewer" all match the code.

## Findings outside this change

**F1.** `stitchwort run --reference` panics printing a `Float`:
`IO.print "${Float.ofNat 3 + 0.5}"` gives `[E-INTERNAL] … entered
unreachable code: a `Text` value` at `crates/driver/src/run.rs:1141`, on
main and on the branch alike. `--machine` and the default run print it.
Worth a ticket.

## Not done

- No whole suites, hash snapshots or import-cost runs: the lane ran
  `hash_stability` and `import_cost`; the verifier reruns them.
- I didn't measure the step savings; the claim of 19-31% is the lane's.
- No test was added (review lane, read-only).
