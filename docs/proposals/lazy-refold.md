# Folding `let` values back lazily in the zonk

Fable paper lane, SW-7334 with SW-7333, 19 December 2026. No code was
changed and nothing was built. Numbers marked **[measured]** were taken
here with `main`'s release binary (built 20:06, `main` at 0002030081, whose
later commits are board and docs only), `check --no-cache --timings=all`,
`STITCHWORT_JOBS=2`, `nice -n 15`, one run each, with macOS `sample` at
1 ms attached to the run. Numbers marked **[read]** come from reading the
code; **[estimated]** are mine.

## 1. Summary

- **The problem.** When the zonk enters a `let` it reads the value back in
  up to three forms at once, whether or not anything under the `let` will
  be folded, and one generated `let` (`%d`) is exempted by name. When it
  then substitutes a solved unknown it walks the solution once for each
  `let` form in scope.
- **The change.** Three steps, each giving the same terms as today:
  1. `refold` first makes one walk that tests every form at each sub-term,
     through an index on the form's outermost shape. Only if something
     matches does it run today's passes, from the first form that matched.
  2. A `let`'s forms sit in a cell that is filled the first time a
     solution is folded under that `let`. A form whose outermost shape
     `worth_folding` would refuse is never read; that replaces the `%d`
     name test.
  3. (Only if step 0's counts justify it.) A computed form is read only
     when the solution has a sub-term with its outermost shape.
- **What it should do.** On the 400 × 3 deriving probe about −0.3 to
  −0.4 s of 7.6 s of elaboration **[estimated]**, nearly all from step 1.
  In ordinary code the whole area is 1 to 2% of checking **[measured]**,
  so the gain there is under 1%. The benefit is mostly the end state: no
  name-based special case, and no cost that grows with `let`s × solutions.
- **Two things in the tickets did not hold up.** The eager reads cost
  about 0.15 s on the probe here, not 0.55 s (section 2). And a cap "by
  the size of the term being folded" is not exact as stated, because
  forms are compared up to proofs (section 4.3); the outermost-shape test
  does the `%d` job exactly instead.

## 2. Measurements

400 × 3 probe (`type Node` of 400 constructors `K (a: Nat) (b: Text) (c:
List Node)`): `N400.Node` 7,560 ms elaboration, 7,316 ms kernel,
73,921,850 steps, 1,869,302 nodes **[measured]**. The elaborating thread
had 6,089 samples, so one sample is about 1.24 ms.

| path (inclusive) | samples | about |
|---|---|---|
| `zonk_let`, all | 650 | 0.81 s |
| its eager reads (`fold::cheaply`) | 118 | 0.15 s |
| of which `value_forms_reading` | 87 | 0.11 s |
| `zonk_solved` under it | 449 | 0.56 s |
| of which evaluating the solution | 102 | 0.13 s |
| of which `quote_as_written` | 62 | 0.08 s |
| of which `refold` | 268 | 0.33 s |
| `refold`'s comparing (`same_in`) | 228 | 0.28 s |
| `same_in`: `proofs_skipped`'s scans for unknowns | 124 | 0.15 s |
| `same_in`: allocating (work list, spines) | about 100 | 0.12 s |

- **SW-7334's 0.55 s is not reproduced.** The eager reads are 118 samples,
  0.15 s. SW-7321's counter gave 1.25 s for 10,881 `let`s before its fix,
  0.71 s of it `%d`, hence 0.54 s; a timer around 50 µs reads may have
  counted itself. One run, one method: step 0 below counts it properly.
- **SW-7333's 0.3 s is confirmed (0.33 s), but its cause is not.** The
  SW-7323 review read the cost as walking (`fold_back`), not comparing.
  Here 85% is inside the comparison. `same_in` allocates a work list for
  every call, and for two applications it builds both spines and scans
  each proof argument of both sides for unknowns before it has compared
  the heads **[read]**. So a comparison that is bound to fail at the head
  still costs two allocations and several sub-term scans, once per
  sub-term per `let` form.

Ordinary code. `Aoc.Year2026.Day09.Proofs.Part2` with its imports
(`--exact --no-project-cache`; 77.2 s elaboration in all, 47,291 samples
on the first worker) **[measured]**:

| path | samples | share |
|---|---|---|
| `zonk_let`, all | 745 | 1.6% |
| its eager reads | 188 | 0.4% |
| `lift`'s `around` (the same reads, for lifted helpers) | 529 | 1.1% |
| `refold`, every caller | 224 | 0.5% |

Four `examples/accept` files, too short to sample (elaboration of the
slowest declaration, steps, largest read-back) **[measured]**:

| file | declaration | ms | steps | read-back peak |
|---|---|---|---|---|
| `let-chain-match.sw` | `Main.chain` | 166 | 2,166,004 | 10,001 |
| `large-hypothesis-let.sw` | `Main.unwrap` | 1,576 | 18,001,084 | 5 |
| `derive-ord-data.sw` | `Main.Shape` | 25 | 262,227 | 446 |
| `let-match-decided-after-retry.sw` | (std dominates) | 109 | 1,182,583 | 617 |

`let-chain-match.sw` is worth a look in step 0: a hand-written chain of
40 `let`s has a read-back that ran to the 10,000-node limit, the same
symptom as `%d`. Whether it is `zonk_let`'s read was not established.

## 3. How it works today **[read]**

- `zonk_let` zonks the type and value, then under `cheaply` (an attempt
  within `cheap_limits`: 100,000 steps, 10,000 nodes) reads the value as
  written, folded and unfolded (`value_forms_reading`; a function has no
  forms, a proof only the first), drops those `worth_folding` refuses,
  adds the value as elaborated if it is an annotated lambda, and, if any
  form is left and the value mentions an enclosing `let`, reads it again
  with those `let`s as their values (`in_context`). The body is zonked
  with the list `in_context ++ lets ++ normals`.
- `zonk_solved` evaluates and reads back the solution, then `refold` runs
  one `fold_back` pass per entry of that list, in order. Each pass
  replaces, outermost first, every sub-term equal to the form up to
  proofs (`same_shifted_but_proofs`) by the `let`'s variable. A later
  pass sees the earlier passes' result.
- The list's order is meant: a `let`'s in-context forms come before the
  enclosing `let`s' forms, so `192 * length` with `length`'s value in it
  is folded whole before `length`'s value inside it is (SW-5953).
- The other readers: `lift.rs`'s `around` builds the same list for a
  draft's context, each form folded against the forms before it, cached
  per draft until an unknown is solved; `check/ctx.rs`'s `share_lets`
  builds one for the costly `let`s and folds a single term at once.

## 4. Design

### 4.1 `refold`: find first, then fold (SW-7333)

`refold(term, lets)` becomes:

1. **Index.** Each form in scope for this call (`scope ≤ level`) gets a
   key from its outermost node through locations: the variant; for an
   application the head's variant, the definition if the head is one, and
   the number of arguments; for a constructor or data type its identity
   and argument count; for a projection the record type and field. Two
   terms with different keys are never equal to `same_in`: every arm
   needs the same variant, the application arm needs as many arguments
   and equal heads, and the last arm is `false` **[read]**. Variable
   heads are left out of the key because the form is compared shifted.
2. **Find.** One walk of `term`, shaped like `fold_back`. At each
   sub-term it compares the forms that share the sub-term's key, in list
   order, and records the lowest list index that matches anywhere. It
   descends into every sub-term, matched or not.
3. **Fold.** If nothing matched, return `term` unchanged. Otherwise run
   today's loop from the lowest matching index, and after each pass that
   changed the term, find again among the later forms.
4. **Deep terms.** If the finding walk runs out of nesting, drop its
   result and run today's loop from the start.

Also, exact on its own and worth doing first: `same_in` compares the two
heads' variants and definitions before it builds spines or scans proof
arguments, and allocates its work list only when the outermost nodes
agree.

**Why the terms are the same.** Write `P_i` for today's pass with form
`i`, so today's result is `P_n(… P_1(term))`.

- `P_i(t) = t` exactly when form `i` equals no sub-term of `t`: the pass
  tests every sub-term it reaches, and stops descending only where it
  replaces.
- If the finding walk reports no match, every `P_i` leaves `term` as it
  is, by induction on `i` (each sees the unchanged `term`). If it reports
  lowest index `m`, the passes before `m` leave `term` unchanged for the
  same reason, so starting the loop at `m` is today's computation with
  its no-op prefix removed. The same holds after each pass for the
  remaining forms.
- **Order and ties.** Passes that do something run in list order on the
  same inputs as today, so which form wins a sub-term that two forms
  match, and whether an outer form is tried before an inner one, are
  decided by the same code as today. The finding walk only answers "does
  form `i` occur", which does not depend on the order it tests in. A
  single replacing walk would not be exact: an earlier form can fold a
  part of a sub-term that a later form then matches as a whole only
  because the part is now a variable, and one outermost-first walk tests
  the whole before the part is folded.
- **Errors.** The only error is the nesting guard, a depth check that
  counts no steps **[read]**. A pass that replaces a sub-term doesn't
  descend into it and the finding walk does, so the walk can run out
  where today's passes wouldn't; rule 4 covers that. When it doesn't run
  out and nothing matches, today's first pass walks the same nodes and
  doesn't run out either.

Cost: one walk with an index lookup a node, plus today's passes only for
forms that occur. Today's cost is forms × nodes, each with a failed
comparison.

### 4.2 Forms in a cell, filled on first use (SW-7334)

`Around` changes from `(slot, scope, form)` to an entry `(slot, scope,
forms)` whose forms are a cell filled at most once. `zonk_let` makes two
entries where it makes two groups today: the in-context one at the front,
the as-written one at the back. `refold` fills, in list order, the cells
of the entries in scope before it indexes them. Filling the as-written
cell runs today's code unchanged (evaluate type and value, proof mark,
`value_forms_reading`, `worth_folding`, the annotated-lambda form);
filling the in-context cell fills the as-written one first and then runs
today's code, including "none if the as-written forms are empty" and the
duplicate filter. A `let` whose body holds no solved unknown and no
lifted call never fills.

`lift`'s `around` becomes one cell per draft and trail position, filled
at the first fold. `share_lets` folds at once, so only 4.1 helps it.

**Why the terms are the same.** A filled cell holds what `zonk_let` would
have computed on entry: the inputs are the zonked type and value, the
level, the enclosing entries and the unifier's state, and zonking solves
nothing between entry and the fill. Empty forms change nothing in
`refold`, so "zonk the body with `lets` when there are no forms" and
"zonk it with two entries that fill to nothing" are the same. Three
things have to be checked by the build lane, since they are where "the
same inputs" could fail:

- **The glue flag** (`value_forms_reading` reads it): record it on entry,
  assert it equal at the fill.
- **Budget.** A fill is an attempt with its own limits. If an attempt's
  limits are also cut by what the operation has left, a fill made later
  has a little less, and could fail where the eager read succeeded, only
  within 100,000 steps of the declaration's own limit.
- **Shared computations.** If forcing a call is remembered anywhere
  outside the value it belongs to, the order of reads decides who pays
  for it, and so which attempts fit their limits. SW-7321 already changed
  this (it removed 400 reads) with identical hashes.

The last two only move steps and can only matter at a limit; if either
is real, the lane says so and hashes decide.

**Dropping the `%d` test.** Before a computed form (folded or unfolded)
is read, look at the outermost node the read would produce: force the
value as that read would, and map its variant to a term variant. If
`worth_folding` refuses on that node alone, don't read. Those are: a
variable, a number, `Refl`, a lambda, a `match` on a constructor or a
number, `J`, a quotient form, an unknown, and an application whose head
is none of a variable, a definition or a projection. `%d`'s unfolding is
a `match` on the fields' decisions (SW-7321), so it is skipped by its
shape, and so is any other `let` like it. Exact: the form would have
been read and then dropped by the filter, and a dropped form takes part
in nothing else (`value_forms_reading`'s duplicate test only drops later
forms equal to earlier ones, and the later tests read the filtered
list). The forcing is work the read does anyway. The lane must confirm
from the read-back code that the outermost node follows from the forced
value's variant in each mode; where it can't tell, it reads as today.

### 4.3 Reading a form only where the solution could hold it

Asked for: forms capped by the size of the term being folded. **As
stated this is not exact.** Forms are compared up to proofs: an argument
at a proof position is skipped when neither side has an unknown in it.
So a form of 5,000 nodes can equal a 20-node sub-term of a solution when
the difference is a proof read back in another form, and
`value_forms`'s own doc says this case happens (derived `Ord`'s `%b0 :=
T.%C%0%at %s %e`). A read stopped at the solution's size would lose that
fold. Making it exact needs a size that leaves out proof positions,
counted the same way by the read-back and over the solution: a change to
the read-back's counting for a case 4.2 already removes for `%d`.

What is exact and cheap is the test by outermost shape: a computed form
is read only when the solution has a sub-term with the form's key (4.1),
known from the forced value as in 4.2. A form whose key is nowhere in
the solution matches nothing in it, and neither does any other form
equal to it, so leaving it out of this fold changes nothing, whatever
the duplicate tests then keep. The cost is that forms are then read per
entry and per mode rather than per cell, so the cell holds each mode as
unread, read or failed. I would build this only if step 0 shows reads
left that it would remove; on the probe the reads that remain after 4.2
are 50 µs each and mostly needed.

A matcher that walks the solution against the value itself, reading
nothing it doesn't compare, is the full version of "never read more than
you could replace". It duplicates the three read-back modes and would
fold where today's read fails its limit, so it changes results. Not
proposed.

## 5. Plan

Core zonk code that changes elaborated terms if wrong, so Opus (D2506),
one lane after another on the same files.

| step | what | model | agent time | prediction, 400 × 3 |
|---|---|---|---|---|
| 0 | Temporary counters, removed after: `let`s zonked, cells that would fill, reads by mode and outcome and outermost node, `refold` calls, forms in scope, nodes walked, passes that change the term. Run on the probe, `let-chain-match.sw` and two derive examples. Part of step 1's lane | Opus | 10 min | none |
| 1 | 4.1: `same_in` heads first; find, then fold | Opus | 30 min | −0.25 to −0.3 s; steps unchanged |
| 2 | 4.2: cells, outermost-shape skip, `derive::DECISION` test removed; `lift`'s `around` lazy | Opus | 35 min | −0.05 to −0.1 s; steps a little lower |
| 3 | 4.3's shape test for computed forms, only if step 0 finds reads it removes worth over 1% somewhere | Opus | 40 min | unknown until step 0 |

Stop rules: step 1 stops if step 0 shows most `refold` calls do fold
something (then the finding walk is extra work; keep only the `same_in`
change). Step 2 stops if under a tenth of cells would stay unfilled and
the outermost-shape skip can't be read off the value.

**Tests for each build lane.**

- Hash snapshots identical, nothing re-recorded: `hash_stability`'s
  prelude, examples and projects. Any difference is a failure of the
  lane, not a snapshot to update.
- By name: `unify::tests::a_let_whose_value_mentions_a_later_variable_folds_back_where_it_is_in_scope`
  and `a_let_folds_back_an_occurrence_with_a_different_proof` (both build
  `Around` by hand and need the new shape); the tests in
  `crates/driver/tests/library/derive_cost.rs` and
  `crates/driver/tests/elaboration/nesting.rs` that cite the `let`
  tickets; examples `let-folding-keeps-types.sw`, `let-chain-match.sw`,
  `let-arrow-list.sw`, `derive-many-constructors.sw`, `derive-ord-data.sw`,
  `derive-ord-params.sw`, `derived-std-instances.sw`.
- Node counts and messages on the probe unchanged (1,869,302 nodes).
- New guard tests on `work_counts` (the `test-bypass` counters):
  step 1, comparisons made by `refold` for one solution under `k` and
  `2k` `let`s that don't occur in it grow by under 1.2×, not 2×; step 2,
  a definition of `n` `let`s with no unknown under them fills no cell,
  and a derived `==` reads no unfolded form for `%d` with the name test
  gone.
- A new unit test for the order argument: two forms where the later one
  matches only after the earlier one has folded a part, and two forms
  that both match one sub-term; the result equals the plain loop's.
- Each step gets its performance-log entry with the prediction beside
  the result (D3444).

## 6. Decisions

None for Matt as proposed: all three steps give the same terms, messages
and hashes and only lower steps and time (D3447). A size cap that is not
exact (4.3) would change results and would be his; it is not proposed.

## 7. Not established

- The eager reads' true cost on the probe (0.15 s here, 0.54 s by
  SW-7321's counter).
- How many `let`s have no solved unknown under them, which is all that
  4.2's laziness saves. Not countable without a build.
- Whether attempts' limits depend on the operation's remaining budget,
  and whether forced calls are remembered outside their value (4.2).
- What `let-chain-match.sw`'s 10,001-node read-back is.
- The examples were timed, not profiled; day 9's shares are one run on
  a machine at load 6.
