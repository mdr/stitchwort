# SW-7732: proof marks on the elaborator's variables

An audit of every place in `crates/elab/src` that makes a variable or a
binder, after SW-7702 found one (`enter_branch`) that lost its proof mark.
Read on `main` at `c205f434f1`; programs run on the batch 8 binary
(`ver-batch8/stitchwort`, std from the main checkout). A paper lane: no
builds, no code changed. The programs are in `SW-7732-probes/`.

## Verdict

- **Two bugs shown.** Neither is unsound; both refuse or break programs
  that should check.
  1. A binder bound before its type is known never gets a mark (F1). Three
     ordinary ways of writing a lambda hit it.
  2. A cost statement over a function with a proof among its leading
     `auto` parameters ends in `E-MALFORMED`, "a bug in the compiler" (F2).
- **Nothing found in the dangerous direction.** No site gives a variable a
  proof mark it hasn't earned. Section 3 says what the kernel does and
  doesn't catch.
- **The 160 or so `Value::var` calls** are nearly all one of four shapes.
  About 95 are fine, about 60 are harmless but would be right by
  construction with two small helpers, and 5 are suspicions I couldn't
  show (section 2).
- **The helper that matters isn't a constructor.** F1 can't be fixed where
  the variable is made, because its type isn't known yet. The mark has to
  be looked up when it is asked for (section 4).

## 1. How marks work, and what SW-7702 fixed

`Term::Var` carries no mark. A value's variable does:
`Head::Var(level, apart, mark)`, and `Value::var(level)` is
`var_marked(level, Unknown)`. Rule I (`by_rule_i`, `core/src/value.rs`)
calls two values equal when both are marked proofs, and different when one
is a proof and the other visibly data; with an unknown mark on either side
it says nothing and the comparison goes on structurally. So an unknown mark
can only make the elaborator miss an equality the kernel would accept. A
wrong `Proof` mark is the one that could make two different values look
equal.

The context does this correctly: `Ctx::bind` and `bind_hidden` push
`var_marked(level, mark_of_type(ty))`, and `cx.var_at`, `cx.fresh_var` and
`cx.last_var` give the same variable to code that needs it before or after
the binding. SW-7702 (`e2e0b98242`) changed `enter_branch` to mark each
constructor field from `ctor.field_sorts`, which the kernel computed.

Where marks are read: `by_rule_i` and `both_proofs` in core's `conv`, and
in the elaborator `unify/mod.rs` (`is_proof`, which also reads an unsolved
unknown's type), `unify/calls.rs:256`, `unify/structure.rs:1193`,
`unify/run.rs:80` and `matching/untouched.rs:148`. Anything that only
evaluates a type and reads it back to a term never reads a mark.

## 2. The sites

221 calls of `Value::var(`, 60 of them in `unify/tests.rs` and 11 more in
test modules (`rows.rs` 4, `check.rs` 3, `rewrite.rs` 3,
`counterexample/mod.rs` 1), and 10 of `Value::dummy_var()`. I read each
with the lines around it and sorted it by shape; I did not trace the data
flow of each one to its end, so the classes below are by shape, with the
exceptions looked at more closely.

### Shown bugs

**F1. A binder bound while its type is still unknown stays unmarked.**
`Ctx::bind` reads the mark once, from the type as it is then. An
unannotated lambda parameter has an unknown for a type; when the unknown is
later solved to a proposition, the variable already in the environment (and
in every value built from it) still says `Unknown`, and the unifier's
`is_proof` only looks up a type for unknowns, not variables.
`SW-7732-probes/late.sw.txt` and `late2.sw.txt`:

```
def app [a: Prop] [b: Prop] (f: a → b) (x: a): b := f x

theorem late ∀ (p: Prop) (q: p → Prop) (k: p) (x: q k): Nat = Nat :=
  app (h => (let y: q h := x; byComputing)) k
-- E-TYPE-MISMATCH: expected `q h`, but this has type `q k`

theorem written … := app ((h: p) => (let y: q h := x; byComputing)) k   -- checks
```

Also refused: the same body as a clause lambda (`match | h => …`), as an
unannotated `let f := (h => …)`, and two such binders compared with each
other. With the type written, or with the argument that fixes the type
placed first, each checks. So does every other binding form I tried
(`baseline.sw`: parameters, checked lambdas, clauses, `if h:`, `let`,
`match` on `∃` and `∧`, projections, local theorems, implicit and `auto`
parameters): 14 forms, all accepted.

This is the "fresh variables made without a mark" part of the ticket, and
it is not one of the `Value::var` calls: the call is `Ctx::bind`, doing the
right thing with the wrong information.

**F2. `cost.rs:149`: `ProofMark::NotProof` written on a binder that can be
a proof.** `infer_big_o` rebinds the function's leading implicit and `auto`
parameters around the statement and marks every one `NotProof`. With
`[auto pos: 0 < n]` the kernel refuses the statement
(`SW-7732-probes/cost2.sw.txt`):

```
def pad [n: Nat] [auto pos: 0 < n] (xs: List Nat): Nat := n
theorem padBound: pad.time ∈ O 1 := Cost.mono _ _ _ (Cost.const _ 9) (xs => padTime xs)
-- E-MALFORMED: a function type's binder is marked not a proof, but its
-- type's sort says a proof. Note: this is a bug in the compiler
```

With `?` for the proof the statement elaborates and shows a goal, so the
error only appears once the proof is written. The fix is `Unknown` (or the
mark `cx.mark_of_type(dom)` gives, as line 214 of the same file already
does for its other binder). This is the direction of section 3, caught by
the kernel as designed.

### Fine (about 95)

| Shape | Where | Why |
|---|---|---|
| Evaluate a type or body in an environment of variables, then read it back to a term or look at its head | `derive_induct.rs` (20), `derive.rs` 918, 2080, 2502, `time.rs` 659, 775, 2418, `records.rs` 148, 168, `lib.rs` 6779, `effects.rs` 1867, 1875, 2582, 2593, `partial.rs` 533, 794, `counterexample/inputs.rs` 456, `shared.rs` 168, `unfold_path.rs` 318, `arm_display.rs` 463, 481, 638, `arrow_bind.rs` 168-190, `type_arguments.rs` 107, `closing.rs` 374 | a term's variable has no mark, so nothing is lost; nothing is compared |
| A variable standing for a type parameter | `derive.rs` 1028, `derive_show.rs` 291, `derive_finite.rs` 241 | its type is `Type`, never a proposition |
| A variable compared only with itself, or with the same level from the context | `walk/two.rs` 303-307, `walk/registry.rs` 608, `families.rs` 217, `lib.rs` 3588 and `partial.rs` 810 (both sides evaluated in the same environment), `rewrite/as_written.rs` 980 | the same level is equal whatever the marks say |
| The witness of an `∃` | `cases.rs` 5138, `facts.rs` 593 | `Exists` takes a `Type` (`exists-witness.sw`: `∃ (h: p) => …` is `E-UNIVERSE`), so the witness is never a proof. Still better as `cx.last_var()` |
| `dummy_var()` | all 10 | only the shape of what follows is read (names, arity, a head) |
| Inside the unifier, opening a pattern or an abstraction | `unify/solve.rs` 337, 756, `unify/arguments.rs` 172, `unify/structure.rs` 1101, 1103, `search.rs` 1319, `undo.rs` 340, `matching.rs` 6400 | the result is a solution read back to a term; a missed rule I here is a missed solution, not a wrong one |
| Shown only | `cases.rs` 3351, 3356, `facts.rs` 1439 | `cx.show` |

### Harmless, but should be marked (about 60)

- **Walking a function type and throwing its binder's mark away** (about
  45): `while let Value::Pi(_, _, _, cod, _) … cod.apply(g,
  Value::var(level))`. `interfaces.rs` (9), `dot.rs` (9), `effects.rs`
  1718, 3623, 4615, `partial.rs` 148, 180, 720, 754, `search.rs` 660,
  1162, 1187, 3419, `facts.rs` 2055, 2159, `reading.rs` 433, 1842, 1938,
  `named.rs` 103, 899, `check/infer.rs` 1613, 1662, `check/compare.rs`
  1619, 2361, 2375, `check/apply.rs` 471, 2017, `induct_match.rs` 525, 536,
  `lift.rs` 1498, `library.rs` 1416, `auto.rs` 2780, `equations.rs` 6097,
  `walk/leaf.rs` 324, `rewrite.rs` 3012, `omega/library.rs` 301,
  `lint_unused_ability.rs` 149, `lint_spec_shape.rs` 70. The mark is the
  fifth field of the `Pi` being matched, already derived by the kernel for
  a checked type. Almost all only look at the result's head or arguments.
- **A context variable made again instead of read from the context**
  (about 15): `cases.rs` 1235, 1275, 1301, 1443, 1446, 4372, 4385, 2895,
  3298, 3308, `facts.rs` 1478, 1886, `induct_match.rs` 423, 750, 752, 768,
  `named.rs` 719, `check/infer.rs` 2491, `literal_facts.rs` 77,
  `effects.rs` 6758, `goals.rs` 2516, 2527, `counterexample/mod.rs` 636,
  668. Each sits beside a `cx.bind` of the same level, where
  `cx.env[level]`, `cx.last_var()` or `cx.fresh_var(ty)` is the marked
  one. The variable is usually data (the value being split, a `y` in
  `x = y`); `counterexample/mod.rs` 636 and `goals.rs` 2516 are hypotheses,
  so proofs, but what they feed is a search for inputs and a goal's
  display.
- **Constructor fields, as SW-7702's site was:** `decide_match.rs` 416.

### Suspicions I couldn't show (5)

- `decide_match.rs` 416: the same code as `enter_branch` before SW-7702
  (fields as `Value::var`, substituted for the matched variable). It would
  need a `match` used as a test, on a value with a proof field, whose
  leaf's decision is only right by rule I on that field. I didn't build
  one.
- `interfaces.rs` 1103 (`instance_context`): the unmarked environment is
  the context in which an instance's dictionary arguments are compared "by
  computation" with what resolution finds. An instance with a proof
  parameter that a dictionary argument mentions could be refused. Not
  built.
- `equations.rs` 5170: the context of `proof_is_inert_in` is unmarked
  while `h` is marked. Its own comment says a miss "still gets the `J`",
  so the cost is a longer proof term, not a refusal.
- `unify/structure.rs` 1318 (`types_apart`): an unmarked variable under a
  function type when deciding two types are apart. Apartness feeds rule
  I's "different" answer; I didn't follow whether a variable can make two
  types apart at all.
- `cases.rs` 1235-1446 when the split variable is itself a proof (a
  disjunction): `finder.is_known` is asked about an unmarked copy.

## 3. A mark on something that isn't a proof

**No site does it.** Outside tests, a decided mark reaches a value in five
places: `Ctx::bind`/`var_at` (from core's `mark_of_type` on the type),
`lib.rs:9205` (the kernel's `field_sorts`), `equations.rs:5171` (the `h` of
`if h: p`, always a proposition's proof), and the unifier's binders
(`unify/structure.rs` 220, 232, 1050, `unify/run.rs` 272, `unify/mod.rs`
182), which copy the mark of the `Pi` or `Lam` being opened. On terms,
`Proof` is written at `time.rs` 1528 and `rewrite.rs` 3680, 4033,
`check/transport.rs` 500 (each an equation's binder), `rewrite.rs` 2943,
2952 (guarded by `proof_parameter`, which reads the mark the kernel put on
the definition's type), `time.rs` 3471 and `carry.rs` 90; the last two I
read but didn't trace to the type.

**What the kernel catches.** Every term the elaborator hands over is
checked with its marks compared against the sorts the kernel computes
(`settle_mark`, `core/src/check.rs:966`): a decided mark that differs is
`E-MALFORMED`. F2 shows it working. Marks are cleared before checking only
on the cache's recheck path (`kernel.rs:455-496`), where the kernel derives
them all again.

**What could slip past.** Two things, both outside what a proof depends
on:

1. The elaborator evaluates its own terms before the kernel sees them, and
   the unifier's binders take their marks from those. A wrong `Proof` on an
   elaborator-built `Pi` or `Lam` would make the unifier call two values
   equal for the rest of that elaboration. The term that results is still
   checked, so a wrong proof can't get through; what can is anything the
   elaborator decides and never puts in a term: a lint or hint that fires
   or doesn't, a goal's display, which instance or overload was picked
   when both would check, a `cases` branch shown as closed in a message.
2. `value::mark_of_type` is trusted by the elaborator alone; the kernel has
   its own `prop_mark`. If the two ever disagree, the elaborator's
   variables are wrong everywhere at once, and only the cases that reach a
   term are caught. A test that runs both over the same types (std's
   definitions' binders) would pin them together; I didn't check whether
   one exists.

## 4. Helpers

**For F1, look the mark up when it is asked for.** Nothing at the binding
can know. The unifier's `is_proof` already does this for an unsolved
unknown (`meta_mark`, from the unknown's type). The same for a variable
whose mark is `Unknown`: read the type the context holds for that level
and take `mark_of_type` of it as it now stands. Cost: the unifier needs the
context's types (it has levels today, not types), so either a slice passed
in at the entry points from `Ctx`, or a per-level cell in the store that
`Ctx::bind` fills and `reset` truncates. Variables above the context
(opened binders) keep the mark they were made with. A day's lane on Opus,
since it is the unifier; `late.sw` and `late2.sw` are its tests.

**For the function-type walks, an opener that keeps the mark.**

```rust
/// The codomain of a function type at a fresh variable for its binder,
/// which carries the binder's mark.
fn open_pi(g, cod: &Closure, level: usize, mark: ProofMark) -> Result<Value>
```

or, better, a method on the matched `Pi` so the mark can't be left out.
About 45 call sites, each a one-line change with no change in behaviour
where the result is only inspected; mechanical, a DeepSeek sweep.

**For context variables, the helpers that exist.** `cx.env[level]`,
`cx.last_var()`, `cx.fresh_var(ty)`. About 15 sites.

**For constructor fields,** `enter_branch`'s three lines as a function of
the constructor (`ctor.field_vars(base)`), used by `decide_match.rs` too.

**Then make the unmarked form say so.** Rename `Value::var` to
`Value::var_unmarked` in the elaborator's use (core's tests and the
read-back paths keep a short name), so that the 95 fine sites are a
visible choice and a new call has to pick. With the sweeps above done it
is a rename of what is left.

## Not done

- Each site's data flow to its end; the classes are by shape.
- Programs for the five suspicions.
- `Term::Lam`, `Pi` and `Let` built with `Unknown` (473 mentions): these
  are right by the design, since the kernel fills them in, and I looked
  only at the decided ones.
- `carry.rs:90` and `time.rs:3471` traced to the type they mark.

## Follow-up: the fixes

Built on the same branch after the audit. What changed against the
sections above:

- **F2** is fixed: the cost statement's binders take `cx.mark_of_type` of
  their types. `examples/accept/time-bound-proof-parameter.sw` is
  `cost2.sw` with its proof; it was `E-MALFORMED` before.
- **F1** is fixed as section 4 proposed, with the design and its measured
  cost in `docs/proposals/late-proof-marks.md`.
  `examples/accept/proof-binder-typed-late.sw` holds the four programs
  that were refused.
- **Constructor fields:** `Ctor::field_vars` in core, used by
  `enter_branch` and `decide_match.rs`.
- **The sweep:** 44 function-type walks go through `Closure::open`, which
  takes the binder's mark; about 20 context variables are read from the context
  (`cx.env[level]`, `cx.fresh_var`, `cx.last_var`); the 144 calls left in
  the elaborator are `Value::var_unmarked`, and `crates/elab/clippy.toml`
  refuses `Value::var` there. Section 2 counted nine walks in `dot.rs`
  that are not walks: they build an environment to evaluate one
  parameter's type, which is the "fine" shape, and they stay unmarked.
- **Steps moved, hashes did not.** The sweep was meant to change nothing,
  and every example's hashes are as they were (`hash_stability::examples`).
  On `check --std --no-cache --timings=all List/Filter.sw`, against a
  binary built at the lane's base commit, 21 of 2,233 declarations take a
  few more steps (the most, 486 on 1,186,773, in `Std.Omega.Fact`; 1,879
  in 17 million in all) and none fewer: marks that used to be thrown away
  are now there to be read. I didn't trace which of the sweep's sites
  each of the 21 goes through.
- **The agreement test:**
  `proof_masks::marks_read_off_types_agree_with_the_kernel_s`, over every
  binder of every loaded definition's type.

The five suspicions, each tried once:

| Suspicion | Outcome |
|---|---|
| `decide_match.rs` 416 | marked now. Not shown: `decide-match.sw` needs a decision found only by rule I, and a local `Decidable` instance isn't used for an arm's decision, so its control fails too |
| `interfaces.rs` 1103 | marked now. Not shown: `instance-dictionary.sw`, a dictionary argument written with another proof of the instance's proof parameter, checks before and after; I didn't find why the unmarked variable didn't matter there |
| `equations.rs` 5170 | left unmarked: there are no types to hand at that point. A miss costs a `J`, as its comment says |
| `unify/structure.rs` 1318 | not a bug: `types_apart` compares only the forms of types, and a variable has none |
| `cases.rs` 1235-1446 | read from the context now. No program |
