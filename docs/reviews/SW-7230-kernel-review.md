# SW-7230 kernel review: the row eliminators at the pure row

Reviewer: Fable, 18 Dec 2026. Commit reviewed: `ddf0012441` on `lane/SW-7230`
(`crates/core/src/row_shortcut.rs`; `value::row_shortcut`, called from
`case_tree`; `Builtins::row_shortcuts`; four pins in `pins.rs`; `docs/core.md`,
"The row eliminators at the pure row").

## Verdict

**Merge after fixes.** The kernel side is sound as far as I can find: where
the shortcut fires it gives the value the pinned case tree gives, the pins
cover what it assumes, and forcing, conversion and the kernel's read-backs
are unchanged. One finding needs a decision before merging:

- **F1 (medium, elaborator, reproduced):** the one-step unfolding the
  elaborator uses (`unfold_once`) now takes two steps for `bindDv` and
  `doneD` at the pure row, and the unifier's argument filling stops working
  across that step. A std proof that main accepts is refused on the branch
  with `E-UNSOLVED`. Not a soundness problem; an inference regression, and it
  makes the `docs/core.md` sentence "conversion and read-back are unchanged"
  incomplete. Fix: keep `unfold_once` on the case tree (below), or accept the
  change deliberately and say so in the doc.

F2 to F5 are documentation and tests, none blocking.

## Why the shortcut is equivalent in the kernel

The definitions (`crates/elab/src/std/core/Effect.sw:236-243`, `:478-486`):

```
doneIn  | Empty, value => value                 | Ops _ _, value => Done value
bindIn  | Empty, computation, next => next computation
        | Ops _ _, computation, next => bind computation next
doneD   | Total, row, value => doneIn row value | MayDiverge, _, value => now value
bindDv  | Total, row, c, next => bindIn row c next
        | MayDiverge, _, c, next => bindD c next
```

`row_shortcut` (value.rs:5159) sits in `case_tree` at the point where
`Control::Tree` would be issued, so everything decided before it is unchanged:
hidden-opaque and frozen definitions, `erases_proof` and `erases_result`
(`unfold_now`, value.rs:4759), the arity test (`def.arity == spine.len()`), a
spine with a `J` or projection in it, and the glue decision (a call kept as
`Value::Call` returns before the shortcut is asked). I checked each case the
brief names:

1. **Fires only on what the tree would take the same branch on.** The row
   must be `Value::Ctor` of `Effects`, index `Empty`, no fields; the
   divergence likewise `Total`. An unforced call, a solved unknown, a
   variable, a constructor of another type or `Empty` with fields (ill-typed,
   which the elaborator can evaluate before the kernel sees it) all decline,
   and the tree runs and forces as before. `bindDv`'s tree cases on `d`
   first: with `d` stuck and the row `Empty` the shortcut declines (it needs
   both), and with `d = Total` and the row not a constructor it declines and
   the tree gives the stuck `bindIn row c next`, as before.
2. **Same result.** At `Empty`, `bindIn`'s leaf `next computation` is an
   explicit application of two variables already values; `apply_step(next,
   comp, Explicit)` is what the machine does for it, including the erased
   function, a glued call or a stuck field as the function (`apply_later`
   goes back through `run_on` to `apply_call` / `apply_field`), a neutral
   definition (`Control::Unfold`, glued or not by the usual rule) and the
   ill-typed non-function (the same error). `doneIn`'s leaf is the variable.
   `bindDv`/`doneD` add one unfolding of `bindIn`/`doneIn` with the same
   arguments. Erased and implicit arguments (`[a] [b]`) are never read.
3. **Over- and partial application.** `case_tree` only runs at exactly the
   arity; a longer call is the full call's result applied to the rest, a
   shorter one stays neutral. The shortcut inherits both. The positions rest
   on `def.arity` equalling the shape's count, checked in `register`, and on
   the parameter order, checked by `registry::check_shape`.
4. **Forcing a glued call.** `force_call` pushes `Frame::Unfolded` and calls
   `unfold_now(.., false)`. By the tree, `bindDv Total Empty c k` unfolds to
   the glued call `bindIn Empty c k`, which the same `force` then unfolds to
   `k c`; by the shortcut it is `k c` at once. `force` runs to a non-call
   head either way, so every caller of `force` sees the same value: `conv`,
   the unfolded read-back, a `case` scrutinee, natives. The folded read-back
   forces a call that `matches_at_once` (both of these do, by their trees,
   which `matched_arg` reads from the term, not through `case_tree`); the
   shown read-back visits `unfold_once`'s result again, and the `bindIn`
   call it used to get steps at once too, so it ends at the same value.
   Probes confirm the messages (below).
5. **With SW-6505's `def_call`.** `def_call` ends in the same
   `Control::Unfold`, so nothing new: a six-argument `bindDv` is one call
   and then one shortcut.
6. **While a program runs.** Nothing glues, the row is data and isn't
   erased, and an erased row placeholder isn't a `Ctor`, so it would decline.
   `run`, `run --reference` (the reference evaluator has no shortcut) and
   `run --machine` print the same on both binaries (probe `r.sw`).

Not reached by the shortcut, so unchanged: `walk_tree`, `opens_by_tree`,
`conv_open_bodies`, `same_stuck_trees` and `strip_done` read trees as terms.

## The pins

- A content hash covers the type, the body (the case tree) and, by their
  hashes, everything referred to (`hash.rs`, module doc), so `bindDv`'s pin
  covers `bindIn`, `bindD`, `CompD`, `Effects` and `Divergence`. Data types
  are hashed with their constructors' names, so swapping `Total` and
  `MayDiverge` (two nullary constructors, the one case where the registry's
  by-name lookup could point the shortcut at the other branch) changes the
  hash and refuses the library.
- A library with the same names and other bodies (`--std-dir`,
  `STITCHWORT_STD_DIR`) is refused with `E-BUILTIN` twice over: the
  elaborator's `pins::check_bound_def` (elab lib.rs:5177) and the kernel-side
  `pins::check_def` inside `row_shortcut::register`. An unproved or bodiless
  definition is refused. Under the `test-bypass` feature's
  `stale_pins_fall_back`, a stale definition is bound without its shortcut
  (`bind_builtin_def` returns before `register`), which is right.
- `Builtins::mark`/`rewind` name the new field, so a rewind drops a shortcut
  with its definition.

## Findings

**F1 (medium; elaborator inference, not soundness; reproduced).**
`unfold_once` (value.rs:1500) is "one step, stopping at a glued call". It
calls `unfold_now(.., false)`, so it takes the shortcut: for `bindDv Total
Empty c k` it used to return the call `bindIn Empty c k` and now returns the
value of `k c`; for `doneD Total Empty v`, `doneIn Empty v` before and `v`
now. (`bindIn` and `doneIn` themselves are unchanged: one step either way.)
The kernel has one use, which forces the result at once (value.rs:3426), so
the kernel is unaffected. The elaborator has about fifteen, and those that
look at the step's head or count steps see the difference:

- `unify::structure::unfold_to` (structure.rs:763), used by
  `fill_after_meeting` (calls.rs:346): a call with an unknown argument
  against a call of another definition that unfolds, a step at a time, to a
  call of the first, has its arguments filled from that call. `bindIn [?a]
  Empty ?c k` against `bindDv Total Empty c k` no longer meets the `bindIn`
  call. Reproduced, appended to a scratch copy of `std/List/Windows.sw`
  (programs can't name these definitions, `E-STD-INTERNAL`):

  ```
  theorem List.probeLem [a: Type] (p: Nat → Prop) (c: a)
      (h: p (Effect.bindIn Effect.Effects.Empty c (x => 0))): p 0 := h
  theorem List.probeUse (p: Nat → Prop)
      (h: p (Effect.bindDv Effect.Divergence.Total Effect.Effects.Empty (Nil: List Nat) (xs => 0))): p 0 :=
    List.probeLem p _ h
  ```

  Main's binary: `checked 1 standard library file`. The branch's:
  `[E-UNSOLVED] … List.probeLem's implicit a, not worked out`. Control, same
  file, same branch binary: the same pair of theorems over two definitions of
  the same shape with no shortcut (`List.probeDv True b c next =>
  List.probeIn b c next`) is accepted, so the difference is the shortcut,
  not the elaborator commits main has and the branch lacks.
- `check/apply.rs:485` (an expected call "defined as one of this": `doneD
  Total Empty v` as a `doneIn` call) loses its match the same way; the
  counted loops (`structure.rs:1596`, `walk/registry.rs:525`,
  `reading.rs:1997`) get one step further than before.

In practice it is narrow: only std can write these names, and a folded
read-back never shows `bindDv Total Empty …` (it steps at once), so the case
needs a std lemma stated about `bindIn`/`doneIn` with something left to
infer, met against a pure-row `bindDv`/`doneD` value. The lane's corpus
tests and `hash_stability` didn't meet it. But a filled unknown can also
change an elaborated term, so "no hash moved" is a fact about the corpus,
not a consequence of the design.

Suggested fix (small): `unfold_once` shouldn't take the shortcut, since its
contract is one step; pass that through `unfold_now` → `unfold_unless_float`
→ `case_tree` (a flag beside `glue`, false only from `unfold_once`), with the
probe above as the test, failing before and passing after. The measured
savings are in evaluation and forcing, not in `unfold_once`, so they should
stay; the lane should confirm the map probe's 30.6k. The alternative is to
keep the behaviour and correct `docs/core.md` (F2); that is the
orchestrator's call, but I'd fix it: the entry's promise that nothing but
step counts changes is worth keeping true.

**F2 (low, doc).** `docs/core.md`'s new entry is accurate for the kernel.
Three gaps:

- "so conversion and read-back are unchanged" should carry F1's caveat if F1
  isn't fixed (a one-step unfolding of `bindDv`/`doneD` at the pure row is
  two steps).
- The **Trust** paragraph (core.md:445) still lists what is pinned and what
  registers as "the number natives' definitions, and `Float` with the float
  natives' definitions" and `native::register_native`, `float::register_def`,
  `float::register_data`. The four row eliminators and
  `row_shortcut::register` belong there: this is conversion-relevant trusted
  code, in the same class as the number natives (a stale one would be
  unsound, unlike a float native). `pins.rs`'s module doc and `User::Kernel`'s
  doc ("`native.rs`, `float.rs`, `nat_add.rs`") want `row_shortcut.rs` too.
- Worth one clause: the shortcut is registered only through the elaborator's
  `bind_builtin_def`; a bare `Kernel` has none.

**F3 (low, accepted by policy).** The shortcut skips
`budget.enter_definition` (value.rs:2374), so a resource error that used to
say it ran out in `Effect.bindIn` names the definition entered before it; a
user definition already takes precedence (`Budget::last_entered`), so this
shows only for std-only computations. And as with SW-6505, any outcome
decided by a budget can move (fewer steps): D3447.

**F4 (low, tests).** The two new tests are right as far as they go:
`row_shortcuts_agree_with_the_case_trees` compares against natives-off over
`Empty`/`Ops`/unknown rows and `Total`/`MayDiverge`/unknown divergence, and
`check_work`'s tightened bound (2x) is what proves the shortcut fires at all
(the agreement test would pass if it never fired). Missing:

1. F1's probe, as an accepted case (and `unfold_once` of a glued `bindDv
   Total Empty c k` returning the `bindIn` call, once fixed).
2. Gluing on. The agreement test runs with the kernel's gluing off, so the
   `force_call` → shortcut → `Frame::Unfolded` route and the folded and shown
   read-backs of a glued call are covered only by the corpus. Same
   comparison with `machine.glue` set, reading back with `quote_folded` too.
3. Over-application and partial application: a bind whose result is a
   function, applied to one more argument (`bindDv Total Empty f (g => g) 3`,
   `doneD Total Empty f 3`; both check on both binaries in my probe), and
   four of `bindIn`'s five arguments staying the neutral call.
4. While a program runs: a pure `List.map` program compared across `run`,
   `run --reference` and `run --machine` (my `r.sw` does this by hand).
5. Refusal: a library whose `bindIn` has another body gives `E-BUILTIN`, and
   under `stale_pins_fall_back` binds with no shortcut.
6. A non-`Nat` continuation result (a glued call, a constructor with a call
   inside), and a row that is `Empty` only after forcing (a solved unknown).
7. A kernel-level test in `crates/core/tests/it`, without the elaborator.

**F5 (note).** Natives off turns the shortcut off (`Builtins::row_shortcut`),
so the float gate's `AllNativesOff` mode (`float_gate.rs:364`) and the test
cache's `n0` mode run without it, and the gate's cross-mode comparison covers
it to the extent its program reaches a pure-row eliminator, which is
incidental. The agreement test is the real guard. The reference evaluator has
no shortcut, so `run --reference` is an independent check for runs.

## What I ran

On the branch's worktree, one test:

| Test | Result |
|---|---|
| `package(stitchwort-cli) & binary(running) & test(/examples::soundness/)` | 1 passed (3.8 s) |

Probes, with the branch's release binary (built 18:44, after the last source
edit at 18:34) and main's (18:50, which has four elaborator commits the
branch lacks), both with the branch's std, outputs compared with `diff`.
Files are in the scratch folder `review-7230/p/`.

| Probe | What it attacks | Result |
|---|---|---|
| std probe 1 (`body.txt` appended to `List/Windows.sw`) | `bindDv`/`doneD` at `Total Empty` in statements: over-application, a false statement's message ("computing the left side gives `k c`"), an open goal's "computes to", `xs.map` under `byComputing` | identical output (84 lines) |
| std probe 2 | implicit arguments left to the statement's own unification | identical (both refuse) |
| `fill-probe.sw`, `control-probe.sw` | F1 | **differ**: main accepts, branch `E-UNSOLVED`; the control without a shortcut is accepted on the branch |
| `r.sw` | pure `List.map` (also returning functions, nested maps) under `check`, `check --index -`, `run`, `run --reference`, `run --machine` | identical in all five |

## Not done

- No suites, hash snapshots or step measurements: the lane's are taken as
  reported; the verifier reruns them.
- I didn't dump the four elaborated case trees; the argument rests on the
  source clauses, the pins and the lane's agreement test.
- No code changed, no test added (review lane).
