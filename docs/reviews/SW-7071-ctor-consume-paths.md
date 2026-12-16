# SW-7071 review: constructor-aware consume paths

Reviewer: Opus (paper lane, read only: nothing built or run), 16 Dec 2026.
Branch `lane/SW-7071`, commit 2730a655f. Line numbers are the lane's
(`.claude/worktrees/SW-7071`).

## Summary

The core idea is sound. A field matched out of a parameter's
non-record, non-indexed constructor becomes `Root::Param(i, path)` with a
`Step::Ctor(c, j)` step, not `Root::Part`. The callee changes it in
place, and every caller that passes a value that isn't a last use is
charged `size + 1` of the array at the path: by the counter's
`(ctor, field)` walk, and by a generated helper `f.%copyK…` in the time
function. I found no way for a shared array to be judged unshared that
wasn't already possible for whole-parameter and record-path consumes.
The counter change can't alter any record-path count.

Two problems should stop the merge. The first is a precision regression
in recursive functions over recursive types: whole groups can lose every
in-place verdict. The second is that the cache's "made on demand"
machinery doesn't know about the new helpers. There are also a few
smaller robustness problems, and missing audit cases for most path
shapes and for the `Decidable.elim` `if`.

## Blocking

### B1. Recursion over a recursive type never settles, and the whole group loses its in-place verdicts

`crates/elab/src/consume.rs:2133-2160` (a Ctor step for every
non-indexed type) together with the fixed point at `consume.rs:557`
(`for _ in 0..8`).

A field of a recursive constructor (`rest` in `[a, ..rest]`) is now
`Param(0, [Ctor(1,1)])`. When the callee changes the element and recurses
on the tail, its consumes list grows by one step each round:

```
def pushEach (xs: List (Array Nat)) (acc: Array Nat): List (Array Nat) := match xs with
  | [] => []
  | [a, ..rest] => [a.push 0, ..pushEach rest (acc.push 1)]
```

- Round 1: `a` is owned, so consumes `(0, [Ctor(1,0)])`.
- Round 2: the recursive call judges `rest` against that path, giving
  `(0, [Ctor(1,1), Ctor(1,0)])`.
- Round 3: `(0, [Ctor(1,1), Ctor(1,1), Ctor(1,0)])`, and so on.

After 8 rounds the group isn't settled, so every member gets
`Summary::opaque()` and `analyse(m, false)`. That makes `acc.push 1` a
copy too, though it is in place on `main`. Before this lane, `a` was
`Root::Part`, its change was a `NotOwned` copy, param 0 had no consumes,
and the group settled with `acc` in place.

Any recursive walk that changes an array inside a `List`, `Tree`, or
similar is affected. That includes unrelated parameters of the group, so
time functions change, existing `byComputing` time theorems with exact
numbers may break, and new `W-ARRAY-COPY` warnings appear. I derived this
from the code; it should be confirmed with the example above.

Fix (smallest that restores `main`'s result): if the fixed point doesn't
settle, re-run the group with Ctor steps turned off (`step = None` for
non-records, the pre-SW-7071 `Root::Part`), and fall back to "owns
nothing" only if that also fails. The alternative is to widen a step
through a recursive field (a field whose type is the data being matched)
to `Part`. That still settles, but it overcharges the recursive call a
copy of each head. Add the example above as an accept or cost-audit case
asserting that `acc.push` stays `LastUse`.

### B2. Copy helpers are on-demand products the check cache doesn't recognise

The relevant code is `crates/elab/src/time.rs:282` (`owner_path` only
knows `.time` and the failing suffix), `time.rs:544`, and
`crates/elab/src/cache/mod.rs:5092-5150, 5270-5282`, plus
`cache/shadow.rs:942`.

Helpers are made the same way as `f.time`: by whichever unit first
prepares a time function that reaches `f`, with `note_def` against that
unit's item. All of the cache's rules for such products key on
`owner_path`, which returns `None` for `….%copy0_1c0`:

- **Dead branch.** `library_product(&key)` at `time.rs:544` is always
  `None` for a helper key, so the read-pausing branch never runs. For a
  library callee (`Std.X.f`), the helper `Std.X.f.%copy…` is recorded as
  the component's own definition, and reads of it are recorded as reads
  of a name whose existence depends on load order. That is exactly what
  SW-6365's library-product rule exists to avoid, so the shadow cache
  re-checks spuriously depending on order.
- **Misses that never heal.** `make_time_dependencies` and
  `make_held_time_functions` won't make a helper. An entry holding
  `B.f.%copy…`, in a session that already made it, misses at
  `def_record.rs:744` ("declared already"). An entry depending on a helper
  that isn't made misses on the dependency. Today this mostly works by
  accident: making `f.time` runs `prepared(f)`, which makes `f`'s helpers
  (`ids` are in `copied`). It breaks when the helper's maker didn't make
  `f.time` itself:
  - the callee isn't `charged_by_time`;
  - only the failing-row time was made;
  - `time_of(callee)` failed after `copy_helpers` succeeded;
  - the callee is only in `bare`.

  With `set_time_functions_apart` (bundles and playground entries, the
  §5.3 problem in `docs/reviews/SW-5693-std-cache-split-sizing.md`), such
  an entry misses for good.

Concrete scenario: namespace B defines `f` (consumes through `Some`).
Namespace A's time theorem calls `g`, which calls `f`. Namespace C does
the same.
1. Session 1 checks A then C: A's entry holds `B.f.%copy…` and `B.f.time`.
2. Session 2 checks only C: C makes both and writes its entry holding
   them.
3. Session 3 loads A then C: C's entry is refused because `B.f.time` is
   made already. That case is handled. But if C needed only the failing
   time `B.f.%fail…` (not `B.f.time`), the "made already" check passes and
   the def-record check refuses on the helper: a miss every time in that
   order.

Fix: give helpers an owner the cache understands. Either:
- extend `owner_path` (or add a sibling used by the same call sites) so
  that `X.%copy…` maps to owner `X`, and have `make_time_functions` make
  the owner's helpers for such paths; or
- make helpers only inside `make_time_of_group` for the group's own `ids`,
  and require `time_of(callee)` before charging. That way a helper always
  travels with `f.time` and inherits its library-product treatment.

Either way, add a `check_cache` project test with three namespaces as
above (the lane said it didn't test the cache across components).

## Should-fix

### S1. A refused helper leaves a declared definition with no body

`time.rs:596-609`: `declare_def_at` comes before `define_group`. If the
kernel refuses the body, the declaration stays in the environment
(non-final) and the error is swallowed (`time.rs:845`, `let _ =`). Time
functions avoid this deliberately ("bodies first with a stand-in so that a
refusal leaves no declared definition without a body"). Check the body
before declaring it, or forget the declaration on refusal. Also keep the
reason: on a miss, `copy_helper_cost` (`time.rs:2865`) reports a generic
"couldn't be made", and the real reason (indices, type not data) is lost.

### S2. Mixed paths through an indexed record refuse the caller's time function

Records are always given `Step::Field` (`consume.rs:2133`, `is_record`
ignores indices), but `copy_tree` refuses any type with indices
(`time.rs:663`), records included. On a path such as
`[Ctor(1,0), Field(j)]` through an indexed record, the callee's change is
now in place, the helper can't be made, and every caller's time function
that charges the copy is refused (E-NO-TIME). On `main`, that change was
a copy inside the callee and the times were made.

Fix: emit `Term::Proj` for a `Step::Field` in `copy_tree` (no case
needed, no index problem), or set `step = None` when any data on the path
has indices.

### S3. No machine audit for the `Decidable.elim` `if`

`consume.rs:861` reads `Decidable.elim d (h => t) (r => e)` as a case. In
that reading, each arm's array is owned. That is sound only if every
runtime compiles the elim away. `clauses.rs:719` and `fusion.rs:504` do,
but `lower.rs:1029` special-cases only `IfThenElse`, and I couldn't
confirm from reading that the machine never builds the two closures. If
it does, `a` is captured twice and `push` copies on the machine while the
time charges 1. `examples/accept/array-copy-decided-if.sw` is accept-only.

Add `pushUnlessFull` (with `if h:` too) to `LAST_USE_SOURCE` and to
`a_time_that_charges_no_copy_makes_none_on_the_machine`, as a fresh call
(expect no copies) and a shared call.

### S4. Path shapes with no audit case

The three costs agree by construction on what I read, but only the
`Option (Array Nat)` shape is audited:
- `(c, j)` in the counter (`reference.rs:203`);
- the helper's case tree over `decl.ctors()`, with field types evaluated
  against the data's params and earlier fields (`time.rs:840-866`), and
  the element type quoted at the leaf's depth;
- `Term::Ctor` in `judge` (`consume.rs:1917-1925`).

Add a few `LAST_USE` pairs, each shared and fresh:
- ctor-in-record (`{ slot: Option (Array Nat) }`, matched through a
  `let`);
- record-in-ctor (`Option State`, `st.cells.push`);
- a constructor with two array fields (both changed: two helpers, both
  charged);
- a polymorphic element (`{e} (s: Option (Array e))`);
- a non-`Option` sum with arrays in two constructors (`%copy0_0c0` and
  `%copy0_1c0`).

The recursive-type case is covered by B1.

### S5. Verifier scope

This lane changes verdicts (callee copy becomes callee in place plus a
caller charge) and generates kernel terms that time functions reference.
So existing time functions over parameters of non-record type can change
hash and value. Per the term-lane rule, the verifier should re-run all of
`hash_stability` (prelude, examples, projects) and the cost audit, not
just the three new snapshots. Overmind's whole-AoC check should be
watched for exact-number time theorems over `Option` or `List`-of-array
state.

## Nits

- `consume.rs` `Root::Part` doc ("reached through a callee's result")
  should also mention a field of an indexed type, which is the other
  producer (`consume.rs:2162`).
- `time.rs:544-554` is dead until B2 is fixed. Fix it or remove it with
  B2, rather than leaving code that looks protective.
- The helper key encoding (`_j` for a record field, `_{c}c{j}`) is
  unambiguous and stable. Parameter positions count implicit parameters,
  so renumbering implicits renames helpers. That's acceptable, but worth
  one line in the `copy_key` doc.
- CLAUDE.md asks for the guide to follow user-visible diagnostic changes:
  check whether chapter 6, "Array", describes `W-ARRAY-COPY` cases and
  add the `Some a` one.

## Questions answered

1. **Is the in-place verdict at the callee sound?** Yes, within the
   existing model. A Ctor-path root is in place only when the scrutinee
   is at its last use in the leaf, and every caller with a full
   application is judged against the path:
   - a different constructor counts as fresh (`consume.rs:1920`);
   - a `Within` or `Part` source is `NotOwned`;
   - `sources_of` still refuses non-empty paths, so callback hand-over is
     unchanged.

   The holes that remain (calls without spans, functions stored in
   records) are the same as on `main` for whole parameters and record
   paths. Not new.
2. **Do the three costs agree?** Yes, by construction, for the shapes
   read: record steps map to `(0, j)` in both the helper and the counter,
   and a non-matching constructor gives 0 in both. Untested beyond
   `Option`: see S4. Indexed records: see S2. Recursive types: B1.
3. **Are the helpers sound kernel definitions?** Yes. They are total (a
   finite, non-recursive case tree), typed as `f`'s Π-telescope to `Nat`
   with the same binder marks, and checked by the kernel. Their names are
   unique (`%` can't be written, and the step encoding is injective) and
   stable across checks (deterministic, made in DefId order). Across
   namespaces and libraries, and on replay from the cache, they aren't
   handled: see B2. A refused body leaves a stray declaration: see S1.
4. **Is the `reference.rs` change minimal?** Yes. A record step is
   `(0, j)`, which matches only `Value::Ctor(_, 0, _)`, exactly as
   before. No record-path count can change.
5. **What did the lane leave untested?** The cache across components:
   it's broken in the ways described in B2. The `Decidable.elim` path is
   unaudited (S3).

## Verdict

**Merge after fixes:** B1 (re-run without Ctor steps when the fixed point
doesn't settle, plus the list example as a test) and B2 (cache ownership
of `%copy` helpers, plus a three-namespace `check_cache` test). S1-S4
should be fixed in the same lane; they're small. S5 is for the verifier.
