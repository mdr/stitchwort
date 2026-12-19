# SW-7323: derived `<` and the update lemmas on 400 constructors, and stage 3

19 Dec 2026, Fable paper lane. No code changed, nothing built. Follows
[SW-7300](SW-7300-deriving-profile.md), whose stage 3 this is. Tags:
**[measured]** a command run for this note; **[read]** seen in code;
**[derived]** arithmetic on measured figures; **[estimated]** a
prediction.

## Summary

- **`apply_args_postponing` postpones nothing here.** It is the loop that
  applies a call's arguments, so every nested application stands on its
  frame; the 1.9 s was "elaborating the laws' bodies", not a cost of its
  own. The whole run queues 10 postponed checks, core included
  **[measured]**.
- **Derived `<` is 91% linear in n**: about 9 ms per constructor for its
  four equations (`%fields`, `%equal`, `%flip`, `%trans`), spread over
  ordinary checking, unification, zonking and the kernel. There is no
  single quadratic cost under it to remove.
- **The quadratic cost is in the match compiler, and it is not `<`'s
  alone.** `compile_rows` resolves every row's constructor name again for
  every constructor of the type: n² name lookups for each n-armed match.
  That is **11.3% of the whole 400×3 run, about 1.25 s**, and 13.8% of the
  `List Nat` probe (1.37 s) **[measured]**. It is 59% of the update
  lemmas' time (their "`signature`" is three n-armed matches a lemma), and
  it is in `<`, `==` and `Show` too.
- **A second, smaller one**: the list of instances still to find is
  scanned whole at the end of every application, allocating a vector per
  entry: 0.27 s here, 0.68 s on the `List Nat` probe **[measured]**.
- **SW-7321's path hardly overlaps `<`**: `zonk_let → fold::cheaply` is
  0.73 s in `==` and 0.11 s in `<`. `<`'s zonk time (0.49 s) is another
  path, `zonk_solved → refold → fold_back`, which SW-7321 does not touch.
- **Recommendation**: stage 3a, resolve each row's pattern once per split
  (Sonnet, 20 min, −1.2 s, results unchanged). With SW-7322 (9.5 s
  measured) and SW-7321 (−0.9 s predicted) that lands at about **7.4 s**;
  without SW-7321's gain, 8.3 s **[estimated]**.

## 1. Method

Main's release binary, built 19:30 after the last `crates/` merge (19:28,
SW-7316), copied to scratch; it has SW-7117 (45.2 M values copied on the
probe, against 565 M before) **[measured]**. Probes from the SW-7299 log
entry's generator: n400 and n200 (`K_i (a: Nat) (b: Text) (c: List
Node)`), and f400 (`c: List Nat`). `STITCHWORT_JOBS=2 nice -n 15 … check
--no-cache --timings`, in the background, load about 5.

Quiet runs, no sampler **[measured, one run each]**:

| probe | wall s | elab s | kernel s | steps |
|---|---|---|---|---|
| n400 | 11.06 | 6.38 | 3.92 | 86.0 M |
| f400 | 9.93 | 7.51 | 1.70 | 74.1 M |

Profiles: macOS `sample <name> 25 1 -wait`, started before the check, so
derived `==` is in them; one each of n400 (9,609 samples on the working
thread), f400 (7,489) and n200 (3,735). Stacks were not truncated this
time: `define_inducts` shows whole. The kernel's share of samples (37.0%)
matches its share of the quiet run (35.4%), so samples are converted at
one rate, **1.15 ms a sample on n400** and 1.33 ms on f400 **[derived]**.
Scaling is read from n200 against n400 sample counts: 2× is linear, 4×
quadratic.

Not done: no counters were added (no builds), so call counts below are
read from the code, not counted.

## 2. Where the run goes now

n400 **[measured; seconds derived]**:

| phase | samples | seconds | n200 → n400 |
|---|---|---|---|
| `derive_data_ord` | 3,351 | 3.86 | 2.4× |
| `derive_data_eq` | 2,682 | 3.09 | 2.5× |
| `define_inducts` | 2,112 | 2.43 | 5.4× |
| `derive_update_lemmas` | 751 | 0.86 | 3.2× |
| `derive_data_show` | 130 | 0.15 | 3.0× |
| the rest | 583 | 0.67 | |

f400: `<` 46.8% (4.65 s), `==` 34.8% (3.46 s), update lemmas 9.5%
(0.94 s), `Show` 2.1% **[measured]**. `<` costs 0.8 s more with a `List
Nat` field than with `List Node`, which section 4 explains.

Cutting across the phases, whole run **[measured]**:

| cost | n400 samples | n400 s | f400 s | n200 → n400 |
|---|---|---|---|---|
| kernel (`define_group`) | 3,559 | 4.09 | 1.86 | 3.8× (`induct`) |
| `zonk_let` and below | 1,255 | 1.44 | 1.70 | 2.1× |
| **`pattern_ctor` (match compiler)** | **1,084** | **1.25** | **1.37** | **4.1×** |
| effects walk (`performing_special`) | 340 | 0.39 | 0.40 | 1.8× |
| **`find_ready_dictionaries`** | **238** | **0.27** | **0.68** | **3.6×** |

## 3. Derived `<`: 3.86 s, attributed

By what `definitions` does for the group **[measured; the laws told
apart by their shape in the call tree: `%trans` is the lambda argument
with two nested `J`s, `%flip` the one with one, `%equal` starts with
`let`s]**:

| part | samples | seconds |
|---|---|---|
| checking `%trans`'s 400 equations | ~650 | 0.75 |
| checking `%equal`'s | 664 | 0.76 |
| checking `%flip`'s | 340 | 0.39 |
| `%fields`, `%compare`, the rest of checking | ~170 | 0.20 |
| compiling the four n-armed matches (`pattern_ctor`) | 287 | 0.33 |
| zonking the bodies (`zonk_reporting`) | 554 | 0.64 |
| kernel check of the group | 469 | 0.54 |
| `after_definition`, other | ~220 | 0.25 |

Inside the checking, by innermost cost: evaluation (`run_on`) 24%,
unification 10%, effects walk 6.4% (0.25 s), instance scan 5.6% (0.22 s),
`propagation_plan` 6.5%.

**What is `apply_args_postponing` postponing?** Nothing. **[read]**
`check/apply.rs:371`: it is `apply_args_with`'s loop over a call's
arguments, named for keeping the first failed argument's error, and every
argument's own check runs inside its frame. The laws are applications
nested ten deep (`Ordering.tagsTrans … (%t1 %t2 => let … J … (J …
(Ord.thenTrans … (%p0 %q0 => …))))`), so it is on nearly every stack
under `check_tree`: 1,571 of the 1,873 samples. Its children are
`lambda_arg` (1,134) and `explicit_arg` (959), which are those nested
bodies. The postponement queue for the whole run: 10 queued, 16 resumed
**[measured]**.

**Is it quadratic in n?** No. n200 → n400, under `derive_data_ord`
**[measured]**:

| part | n200 | n400 | ratio |
|---|---|---|---|
| all | 1,413 | 3,351 | 2.4× |
| `zonk_let` | 262 | 551 | 2.1× |
| kernel | 186 | 469 | 2.5× |
| unification (outermost) | 127 | 273 | 2.1× |
| effects walk | 94 | 216 | 2.3× |
| **`pattern_ctor`** | **67** | **287** | **4.3×** |
| **`find_ready_dictionaries`** | **52** | **188** | **3.6×** |

So 3.3 of the 3.86 s is a per-constructor cost of about 8 ms: three
proofs of a dozen nested calls and `let`s each, every one elaborated
from source with implicit arguments to solve. The two quadratic parts
are 0.55 s here, and they are general.

## 4. The two quadratic costs

### (a) The match compiler resolves n² constructor names

**[read]** `compile_rows` (`crates/elab/src/lib.rs:5923`), once it has
chosen the column `j` to split:

```rust
for (c, ctor) in data.ctors().iter().enumerate() {
    …
    for row in rows {
        let pattern = &row.pats[j];
        …
        let fields: Vec<Pat> = match self.pattern_ctor(pattern, types[j].as_ref())? {
```

`pattern_ctor` (`lib.rs:6679`) turns the written name into a data type
and constructor: `resolve_exact_in_call` → `resolve` → `resolve_any`,
with a `format!`, scope lookups by string hash, `proof_private_elsewhere`
and `check_abstract`. Its arguments don't depend on `c`, so for a match
with one row per constructor it resolves each of the n rows n times:
160,000 resolutions for each 400-armed match, to keep one row a branch.

Who pays **[measured, n400]**: update lemmas 437 samples (0.50 s of
their 0.86 s: nine lemmas, each with two n-armed matches in its statement
from `x.{f := v}` and `.g`, and one in its proof); `<` 287 (0.33 s);
`==` 206 (0.24 s); `Show` 70 (0.08 s); elsewhere 84. That is about 30
n-armed matches at 35 to 55 ms each.

This answers the ticket's second question: **the update lemmas'
`signature` (0.7 s) is `signature_type` elaborating the statement's two
field-update matches** (447 of 741 samples), and with the proof's match
59% of the lemmas' time is this loop.

It is not specific to deriving: any hand-written match over a large
`type` pays it, once per match.

### (b) Every application scans every instance obligation

**[read]** `finish_application` → `found_dictionaries` →
`find_ready_dictionaries` → `solve_ready_instances_keeping`
(`interfaces.rs:2675`) walks all of `attempt.obligations` and calls
`ob.meta.spine().0` on each; `solve_tree` (`interfaces.rs:2479`) then
searches the list again with the same call for each obligation it tries.
`Term::spine` (`core/src/term.rs:535`) builds a `Vec` of the arguments to
return the head. The list keeps solved obligations on purpose (`undo.rs`
restores it by length).

**[measured, f400]**: of 594 samples under `find_ready_dictionaries`,
`Term::spine` itself is 161 and allocation under it about 250: 69% is
building and freeing those vectors. The n200 → n400 ratio of 3.6× says
the list grows with the number of equations already checked in the
definition; where it is emptied was not traced. f400 pays more than
n400 (0.68 s against 0.27 s) because a `List Nat` field's comparison
needs `Ord (List Nat)` and `Ord Nat` found, where `List Node`'s is a
direct call of `Node.%m1%compare`: more obligations an equation.

## 5. Overlap with SW-7321 and SW-7322

`zonk_let` under each phase, n400 **[measured]**:

| path | `==` | `<` |
|---|---|---|
| `zonk_let → fold::cheaply → quote` (SW-7321's) | 638 samples, 0.73 s | 93, 0.11 s |
| `zonk_let → zonk_solved → refold → fold_back` | 50, 0.06 s | 425, 0.49 s |

- **SW-7321** should take about 0.1 s of `<` beside its 0.73 s in `==`.
  The SW-7300 note guessed "some of `<`'s 0.65 s"; it is a sixth of it.
- **`<`'s own zonk cost is not SW-7321's.** **[read]** `zonk_solved`
  (`unify/zonk.rs:393`) reads each solved unknown's solution back and
  calls `refold` (`unify/fold.rs`), which walks the whole solution once
  for every `let` in scope, comparing each sub-term with that `let`'s
  value. `<`'s laws bind 8 to 14 `let`s an equation (`%o0…`, `%t`, `%e`,
  `%eu`, `%b0…`, `%c0…`, `%f`); `==` spends 0.06 s on this path. The time is the walking
  (`fold_back` 247 samples of its own), not the comparing (`same_in` 24).
  Linear in n; stage 3c below.
- **SW-7322** (step-form `induct`) is disjoint: `define_inducts` builds
  kernel terms directly and never reaches `compile_rows`, the obligation
  list or zonk.

## 6. Recommendation and plan

Baseline: 10.9 to 11.1 s on main; SW-7322 measured 9.5 s; SW-7321
predicted −0.9 s. Estimates are agent time.

| stage | what | model | est. | predicted n400 | f400 |
|---|---|---|---|---|---|
| 3a | `compile_rows`: resolve each row's pattern in the split column once, before the loop over constructors, and index it in the loop. Guard test: resolutions counted on a 50-armed match are linear. Log entry | Sonnet | 20 min | **−1.2 s** (11.3% of the run; n of the n² lookups stay) | −1.3 s |
| 3b | Obligation scan: a head accessor on `Term` that allocates nothing, used where the obligation list is scanned (`ob.meta.spine().0`, nine sites in `interfaces.rs`); first count the list's length at each scan on n400 and f400, and if it runs to thousands, also start the scan at the first obligation not known solved | Sonnet | 25 min | −0.15 s | −0.4 s |
| 3c | `refold` in `<`: count solved unknowns × `let`s in scope × solution size on n400 first. If the passes are mostly misses, make one walk test all the `let`s at each sub-term. Terms must come out identical (hash snapshots) | Opus (changes what zonk builds if wrong) | 40 min | −0.3 s, uncertain | −0.3 s |
| 3d, not recommended now | The effects walk repeated at each nested `let` and `J` (`performing_special`, 0.39 s) | | | −0.2 s at most | |

Notes for 3a's brief:

- Results, messages and hashes must be unchanged: `pattern_ctor` takes
  `&self` and the same arguments each time round, so the lookup's answer
  and any error are the same. One difference to keep: for a type with no
  constructors the loop body never runs, so the lookups must stay lazy
  (first use) or be skipped when `data.ctors()` is empty, or a pattern's
  error could appear where none did.
- The other calls in `compile_rows` (the choice of column, the tuple
  check) run once per row per split and are not the cost.
- Stop rule: if a count shows fewer than about n²/2 `pattern_ctor` calls
  per n-armed match at n = 100, the cost is elsewhere; report instead.

What is left toward 8 s **[estimated]**:

| | n400 | f400 |
|---|---|---|
| main today | 10.9 | 9.9 |
| + SW-7322 (measured by its lane) | 9.5 | 9.9 (no `induct`) |
| + SW-7321 as predicted | 8.6 | 9.1 |
| + 3a | **7.4** | 7.8 |
| + 3b | 7.25 | 7.4 |
| + 3c | ~7.0 | ~7.1 |

3a alone reaches the 8 s mark if SW-7321 delivers, and 8.3 s if it
delivers nothing. After all of these the run is about 2.9 s of `<`,
2.0 s of `==`, 1.0 s of `induct`, 0.35 s of update lemmas: `<` then is
almost wholly the linear 8 ms a constructor. Lowering that means
generating less to elaborate (laws stated once over a shape and
instantiated, or built as terms as `induct` is), which is a design
question, not a profile fix, and not proposed here.

## 7. Not done

- One sample a probe, on a machine at load 5; phase shares could move a
  point or two. The 4.1× and 3.6× ratios rest on n200's smaller counts
  (266 and 66 samples whole-run).
- No call counts: the n² in 4(a) is read from the loop and matches the
  4.1× scaling; the growth of the obligation list in 4(b) is inferred
  from the 3.6× and not traced to where the list is cleared.
- `refold`'s cost model (unknowns × `let`s × size) is read, not counted.
- The linear 8 ms a constructor was not broken down by equation beyond
  section 3's table.
