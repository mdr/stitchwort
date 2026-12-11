# Review: SW-6578, the mark validator checks a type glued (lane/SW-6578, c769fab6b)

Paper review: code read only, nothing built or run.

## Verdict

**Merge as it is.** The change does not remove any check the validator was
written to make, and the one thing the unglued re-check could incidentally
notice was mostly thrown away by the code around it. Two small follow-ups
are worth filing (below); neither blocks the merge.

## What `validate_marks` validates

`reference::validate_marks` (`crates/core/src/reference.rs`, about line 2389)
is the proof-mark validator of docs/core.md, "Proof marks". It runs after a
group is installed (`check.rs` `install_group`, about line 2950, inside
`Budget::uncounted`, skipped on a cache replay). It checks marks, not types:

1. the definition's own mark, `Def::proof`, against the sort of its whole
   type, from `check::check_type` on the installed type term (the line the
   lane changed);
2. each written function type's binder mark against its domain's sort, again
   by `check_type` (`validate_pi_marks`);
3. binders that only appear once the type is computed (`validate_computed_marks`);
4. each parameter's lambda mark against its binder; every local mark decided.

It is not the reference evaluator. It calls the kernel's own `check_type`,
so the kernel's evaluator and conversion do all the work. Its independence
is in the route to the mark, not in the machinery:

- The kernel's mark is `def_mark` -> `prop_mark` (`check.rs` 3286, 757): it
  peels the binders of the kept type's value and reads the result's sort off
  a stuck head (`sort_of_stuck`).
- The validator's is the sort `check_type` infers for the type term as a whole.

The lane keeps that difference. Both routes existed before and both exist
after.

## What the unglued mode gave

Before the lane, check 1 ran in `in_kernel_modes`' ambient state: gluing
off, nothing transparent (`machine.rs` 85-93). So the lane's
`transparent.set(Default::default())` changes nothing at the kernel's call
site; it only matters to a test calling the validator directly. The real
change is gluing on.

Checks 2 and 3 were already glued (SW-4802). Check 1 was the only unglued
part, and nothing in the code, the doc or SW-4671's commit says that was
chosen: it was the ambient mode. docs/core.md describes the check as "each
definition's mark against its whole type's sort", with no mode.

So the unglued run gave, by accident, a second evaluation of each
definition's type in the other mode. What it could report from that:

- **A type the kernel accepted glued but which fails unglued** (the
  brief's example, a gluing bug letting an ill-sorted type through): **not
  reported.** The code is

  ```rust
  let Ok((_, sort)) = crate::check::check_type(&mut cx, &def.ty) else {
      continue; // out of resources: no answer, as the kernel would give
  };
  ```

  Every error, not only running out, skips the definition. An unglued
  type error was swallowed. The old check could not catch this failure.
- **A type that checks in both modes with different sorts**, where the
  kernel's mark agrees with the glued one: reported by the old check, not
  by the new. This is the only loss. For it to happen, forcing a glued call
  would have to produce a different sort from computing it eagerly, in the
  type of a type (`x: F 3` where `F 3`'s own type is a call that computes to
  `Prop` or `Type`). A sort is otherwise read from declared types and
  codomains, which no mode changes.

That remaining case is a bug in `force` on a `Value::Call`, which is tested
directly and much more widely elsewhere: `crates/core/tests/it/glue.rs`
(glued against unglued on everything that looks inside a value), the
machine against the reference evaluator (`proofs/differential.rs`), the
equality-rule mode tests (`proof_equivalence.rs`, `conv_shortcut.rs`), and
every body check, which runs glued. A validator of marks, on definition
types only, with errors swallowed, was a poor place to rely on for it.

Against that, the unglued mode cost something real: the validator computed
what the kernel deliberately doesn't (SW-1779, D3680), so any definition
whose type holds a large call was either slow or, after the step limit,
skipped without validation. Glued, those definitions are now actually
validated. For those definitions the lane gains coverage.

The new check is also the right one by the doc's own rule for check 3:
validate what the kernel did, in the mode the kernel did it, by another route.

## Alternatives considered

- **Unglued with a small budget of its own, skipping when it runs out.**
  Brings back only the differing-sorts case above, and still skips exactly
  the definitions where gluing matters. Not worth it in the validator.
- **Glued for conversion, unglued for sort inference only.** Not a
  separation the code has: `check_type` infers a sort by checking the
  term, and the comparisons that blew up are part of that. It would need a
  second sort reader, which is what `prop_mark` already is.
- **If a glued/unglued sort cross-check is wanted**, it should be explicit
  and should report, not sit in a `let ... else continue`. A sketch, after
  the glued check in `validate_marks` (the `Limits` values are a guess;
  `Budget::aside` and `Limits { work, stack, size }` are in `budget.rs`):

  ```rust
  // The same sort unglued, within a small budget: running out says nothing.
  let small = Limits { work: 20_000, ..g.machine.budget.limits() };
  let unglued = g.machine.budget.aside(small, || {
      let was = g.machine.glue.replace(false);
      let mut cx = crate::check::Ctx::new(g, def.span);
      let r = crate::check::check_type(&mut cx, &def.ty);
      g.machine.glue.set(was);
      r
  });
  match unglued {
      Ok((_, other)) => assert!(other == sort, "internal error: `{name}`'s type has sort {sort:?} glued, {other:?} unglued"),
      Err(e) if e.is_resource() => {}
      Err(e) => panic!("internal error: `{name}`'s type checks glued but not unglued: [{}] {}", e.code, e.message),
  }
  ```

  The last arm is the one that would catch the brief's example, and it is
  new behaviour: the known completeness gaps between modes (docs/core.md,
  the `#[ignore]`d cases in `proof_equivalence.rs`) are said to fail in
  every mode alike, but that should be confirmed on the fuzzer before
  turning it on. I'd file it as a possible fuzz oracle, not add it here.

## Follow-ups worth filing (not blockers)

1. **The validator swallows non-resource errors** in checks 1 and 2
   (`let Ok(..) else { continue }`, and `Err(_) => None` after
   `validate_pi_marks`), while check 3 panics on them. Now that check 1 runs
   in `declare_def`'s mode, a non-resource error there means the installed
   type doesn't re-check, an internal error. Make both `Err(e) if
   e.is_resource() => continue, Err(e) => panic!(..)`. Caveat: types
   installed by `retype_def` and `assume` should be read first, in case one
   is checked under a different mode; run the elaborator fuzzer on it.
2. **docs/core.md, "Proof marks"**: add a clause that the whole-type check
   runs glued under no transparency, as `declare_def` does. The paragraph
   already gives the mode for the computed binders, so the omission now reads
   as if the mode didn't matter.

## Smaller notes on the diff

- The comment's "as the kernel would give" on the `continue` is unchanged
  and still inaccurate (see follow-up 1).
- `FUZZ_INPUT` in `fuzz_elab.rs` is test-harness only; `state: 0` means a
  failure report's generator state is meaningless for a replayed file,
  which is fine.
- The example and its hash snapshot are the regression test; it is a
  slowness fix (15 s to 0.5 s, the lane's figures, not re-measured here), so
  there is no failing-before assertion, only the time.
