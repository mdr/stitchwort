# SW-7375 review: unrolling recursive functions over literal lists

Opus review of `lane/SW-7375` (f8a958f851; handler removal stage 5,
step 2), 20 Dec 2026.

## Verdict

**Merge.** I found no miscompile, by reading the code or in probes. The
rule only chooses what to copy. The copy itself is made by the existing
`copy_for`/`Redirect`/`Renamer` machinery, which puts a shape and its
holes in for a parameter. That substitution is sound whatever the
analyses decide. Everything the optimiser sees is pure and total
(ticks come later; effects and Abort are values), so reordering or
duplicating a hole's evaluation can't change output. Termination is
bounded several ways. Copy counts matched in every probe: machine and
native, rule on and off. One test was changed on review (question 4).
I have three small follow-ups, none blocking (end of this note).

## 1. The rule: termination and order

**Termination.** Each unrolled copy's call on the rest is a fresh
`specialise` call, with a shape strictly inside the one copied for.
Where the shape doesn't shrink, other caps stop it:

- *A rebuilt list that grows* (`grow [x, x, ..r]`): the shape passes
  `UNROLL_CELLS` and `chain` returns `None`. The probe made six copies,
  then the call stayed generic. Answer right.
- *A permuted list* (`swap2 [b, a, ..r]`): the holes are open, so the
  permutation has the same shape and key. The copy cache returns the
  same copy, and `swap2[5]` and `swap2[6]` call each other. That is
  exactly the original's recursion. With differing closures as
  elements, permutations get distinct keys, bounded by
  `COPIES_PER_FUNCTION` (64) and the budget.
- *Cyclic data*: none can exist. A `let`'s value is built before its
  slot is bound, so `Known` facts can't refer to themselves.
- *Mutual recursion* (`evens`/`odds`): `spine` needs no `recursive` and
  works across the pair. `spine_end` is set only for a call to the same
  origin, so the `[]` end of a mutual chain stays a plain call. Copies
  made: `odds[0..3]`, answer right.
- *A list inside a list*: `same_type` chains every field of the same
  type, inner lists included, so `UNROLL_CELLS` counts all cells.
  Inner lists of another type stay holes. `totals [[1, 2], [k, 4], [],
  [5]]` and `applyRows` over rows of closures both agree.
- *The per-call cap*: the cap is per specialisation, not per source
  list. With an 8-element list (9 cells), `firstSome` is inlined at the
  call and takes the head, then its `%match1` unrolls the 7-element
  rest. A 9-element list falls back to the generic loop. That is
  harmless: every unrolling still starts from a chain of at most 8.
- *Depth*: the unrolled copies nest one level per element. They are
  made non-plain, so a copy at `nested >= EARLY_DEPTH` is refused. The
  copy above it then builds the rest as cells, and `Own` marks it
  `worse`. That cascades upward, and the call gets the plain copy, or
  none. `UNROLL_CELLS = EARLY_DEPTH = 8` is what makes a full-length
  chain fit when unrolling starts at the top level.

**Waiving `fixed` (`loose`).** Lean's "passed on unchanged" rule is
about termination and cost, not meaning. `Redirect` sends a recursive
call to the copy only when every known position passes its parameter
unchanged (`same_variable` on all of `positions`). Any other call goes
back through `specialise`. So with `fixed` dropped, the copies stay
right, and only their number changes, bounded as above. `loose` also
waives `fixed` for the non-chain arguments of such a call, such as a
growing continuation. That too is bounded: by `SHAPE_DEPTH` for nested
closure shapes, and by the chain's length.

**Order, effects, Abort, ticks.** A hole may be a non-trivial
expression: the field of a `Ctor` written directly as an argument.
The copy's call then evaluates the kept arguments first and the holes
after, not field by field in place. Shapes of closures already did
this, and it can't be seen because the IR here is pure and total. An
effect is a `Comp` value, and in twins Abort is a `Raised` value.
`%tick()` is added by `direct::apply` after both optimiser runs
(`direct.rs`, "Nothing may drop a tick"; `optimize_twins` runs "before
any `{Partial}` twin exists"). A `{Partial}` function recurses through
`pfix` and requests, not direct calls, so it is never unrolled
(`partial.sw` probe: no copies of `tryEach` or `cycleAll`).
`partial_direct::` checks that tick counts match, and passes.

**`[reuse]` and copy counts.** `reuse` runs after the optimiser on the
final IR, so the machine and native code see the same program.
Unrolling passes the array elements as holes, so a uniquely held array
stays unique. A temporary native test (not committed) ran `arrays.sw`
and `returns.sw` through the in-process counter, as `copy_model.rs`
does. Copy counts were equal on the machine and in native code, with
the rule on and off: 5 copies / 250 elements, and 1 / 13. The copies
are only charged to other definitions (`bumpEach[cells]` with the rule
off; `bumpEach` and two lambdas with it on).

**A copy that rebuilds the list.** `only_applied` follows reads of the
parameter itself, not of a field the match bound. So a function that
returns its tail (`afterFirst … => rest`) passes the analysis, and its
copy would build the tail's cells from the holes. `Own` counts the
chain's `Cons` nodes and marks such copies `worse`. In the probe,
`afterFirst[24..27]` were made and left unused, and `main` calls the
original. That is a cost check, not a correctness one. In a corner it
could let through a copy that rebuilds part of a list: when the
original itself builds as many cells of that constructor as the copy
rebuilds. Output is unaffected.

**`known.sort_by_key`.** This is needed and right. `copy_for` numbers
the holes in parameter order (`base = next_open` over `0..params`), and
the call appends holes in `known`'s order. The two loops now push
chains first, so without the sort the holes would be passed in the
wrong order: a real miscompile, which the sort prevents.

## 2. A `let` of a small literal split into lets

`let xs = [f, g]` becomes `let a = f; let b = Cons(g, Nil); let xs =
Cons(a, b)`. That builds the same values in the same order, one cell
each. `data_value` admits only trivial values, closures and partial
applications of such values, and constructors of them, never a call,
so nothing with work or an effect moves. After the split, `xs` is
`Known::Ctor` with trivial fields, and a match on it reads `a`
directly. If `xs` is still read later, `a` is held by both the cell and
the arm, as it was when the arm read the cell's field. If not, the
cell isn't built at all. Neither turns one allocation into two, and
array copy counts were unchanged in the probes (list of arrays
`[a1, a2, a1]`, list of fresh arrays). The same split already applied
to records of functions (`makes_record`).

## 3. `unaliased` in the second run

It is correct for what it's used for. Its result feeds only the
analyses: `used_here`, `only_applied`, `exploited`, `fixed`,
`passed_on` and `looked_up`. `Redirect` and the copy are built from
`body.expr`. So a mistake in it could only make a copy better or worse
than expected, never wrong. It is also right in itself on bodies the
first run packed: the `Packer` gives slots by depth, so a variable `q`
that `let s = q` aliases is never rebound inside `s`'s scope, and its
scoping of `let` and arm fields (save and restore) is right.

It has one weakness: it removes keys that are shadowed but not entries
whose *target* is shadowed. On a body with non-stack slot reuse, it
could follow an alias to the wrong binding. Again, that only affects
the analysis.

## 4. `a_slot_bound_at_one_handle_site_is_not_read_at_the_next`

The property it guards is in `direct::apply`'s translation of handle
sites (it runs with `optimize: None`), not in the optimiser. So
lowering with unrolling off didn't weaken it. Still, it is better that
it doesn't depend on the switch. I changed its source so that `runEach`
gets a list built at run time (`jobs (IO.args().length + 1)`, a
`List.replicate`), which nothing unrolls, and dropped the
`with_unroll(false)`. Its own check, "the program as built" (`[5]
[4]`), shows that the edited `runBoth` is the one that runs. It passes
with unrolling on (commit "Slot test reaches runBoth through a run-time
list, with unrolling on").

## 5. Evidence

Each command was run on its own, with `STITCHWORT_TEST_THREADS=2
NEXTEST_TEST_THREADS=2 nice -n 19`:

| Tests | Result |
|---|---|
| native `it`: `handler_direct::`, `partial_direct::`, `copy_model::`, `n4::` | 45 passed |
| native `it`: the slot test after the change | passed |
| rt lib (`kind(lib)`) | 87 passed |
| rt `it`: `partial_handlers::` | 4 passed |
| cli `running`: `copy_model::` | 1 passed |

The probes are in the scratch folder, `SW-7375r/p`. Each ran on the
machine and natively, with `STITCHWORT_UNROLL` set to 1 and to 0. All
four outputs were identical in every case, and the machine's
`--profile` copy counts were equal with the rule on and off:

- `arrays.sw`: closures that `set` an array, one that captures and
  updates a shared array, a list of arrays with one array twice, and
  fresh arrays. Unrolled (`applyAll[4..10]`, `bumpEach[0..3]`); 5
  copies both ways.
- `nested.sw`: a list of lists of numbers, and lists of lists of
  closures.
- `io.sw`: elements that print, run forwards, backwards
  (`runBack rest; f()`) and until one succeeds. The order of output is
  unchanged; unrolled `runAll[3]`, `runBack[1..2]` and `firstOk[0]`.
- `returns.sw`: a function that returns the list it was given
  (`dropSmall`, not unrolled), one that returns its tail (`afterFirst`:
  copies refused by `Own`), one that returns a list of arrays which is
  then updated (one copy both ways), and rotated, permuted and growing
  lists (above).
- `sizes.sw`: lists of 7, 8 and 9 elements (8, 9 and 10 cells), and of
  2.
- `mutual.sw` and `partial.sw`, as above.

## 6. Any literal list of at most 8 cells, as a default

This is reasonable. The rule is general, it is bounded, and its cost
and `Own` checks keep copies that would cost more at run time unused.
It also catches the plain-code cases the ticket's framing missed
(`List.map`, `lengthOnto` and users' loops over a literal list). Where
it costs:

- **Code size.** One literal-list call site makes up to 8 copies of the
  function. Copies refused as `worse`, and those a later unrolling
  supersedes, stay in the program. I don't see a pass that removes
  globals unreachable after the optimiser (`specialise::reachable` runs
  before it, in `lower.rs`). Globals in the IR went from 45 to 69 in
  `returns.sw`, 22 to 37 in `sizes.sw` and 22 to 33 in `arrays.sw`.
  The executable for `returns.sw` grew only 448 bytes, though, so most
  of Day 18's +7.5% is the second run copying more twins once it sees
  their parameters, as the lane says, not dead copies.
- **Compile time.** Each early copy is simplified at once (up to 8
  deep), and `worse` ones are simplified and thrown away. This is
  bounded by the budget. I didn't measure it; the verifier's or
  Overmind's timings would show a regression.
- **Lists of plain data.** `[1, 2]` given to a recursive function
  unrolls too (`sumUp [1, 2] 0` in `handler_direct.rs`). That usually
  folds to a constant, and it is harmless either way.

## Follow-ups (for the orchestrator to file)

1. **Prune globals no root reaches after the optimiser**, so that
   `worse` and superseded copies aren't lowered or compiled. This is
   small; measure exe size and compile time on Day 18 of 2020 before
   and after.
2. **`Own` compares counts of builds, not where they happen**, so a
   copy that rebuilds part of the list it was given can pass when the
   original builds as many cells. This only matters for cost. A
   sharper check would count builds from the shape's holes.
3. **`with_unroll` doesn't restore the switch if `f` panics**. It is
   test-only, and a drop guard would fix it. Not needed now that only
   one test uses it.
