# SW-7364 review: refinement keeps an unsolved unknown's applications shared

Fable paper lane, 20 Dec 2026. Reviewed `git diff main...lane/SW-7364`
(commit `8861561729`: `crates/core/src/check.rs`, a test in
`crates/core/tests/it/rebuild.rs`, `examples/accept/let-bound-matches.sw`
and its hash snapshot). No code changed by this review. Marks:
**[read]** from the code, **[measured]** run here, **[argued]** reasoning
not checked by a run.

## Verdict: merge

The identity argument holds for both halves of the change, the kernel's
behaviour is the same value for value, and nothing I probed or ran differs
from main except the programs that ran out of resources before. Three
follow-ups below, none of them a condition of merging.

## 1. Is the result the same value as `eval(ρ, quote_folded(v))`?

Yes. The pieces, each **[read]**:

- **Readback.** `quote_as`'s visit of `Value::Neutral(Head::Meta(m), spine)`
  writes `Term::Meta(m)` as the head and the spine by shape
  (`value.rs`, the `Value::Neutral(head, spine)` arm): `App(icit)` with the
  argument read back alone, at the same level (a spine binds nothing).
- **Evaluation.** `Term::Meta(m)` evaluates to `g.meta_solution(m)` or,
  with none, `Neutral(Meta m, [])` (`value.rs:2802`). `apply_step` on a
  neutral whose head isn't a definition pushes `Elim::App(arg, icit)` and
  returns it; nothing there looks at whether the head is a variable or an
  unknown. So the readback's evaluation is the same head with each argument
  the evaluation of its own readback, which is what `Rebuild::build` and
  `applied` make.
- **Implicitness** is kept: `build` zips the old spine with the new
  arguments and writes `Elim::App(arg, *icit)`.
- **The same question, the same answer.** `Unchanged::look`,
  `Rebuild::head_applied` and the evaluator all ask
  `g.meta_solution(m)`, of the same store, and substitution solves
  nothing (it reads back and evaluates; unification isn't reachable from
  it). So "unsolved" can't change between `visit` and `build`, nor while
  `Unchanged::seen` or `Rebuild::spines` hold an answer: both live for one
  `substitute`/`refine_in`/`reread` call.
- **Solved later.** This is the question that could be silent, and it
  can't go wrong: the new code returns, at the time of the substitution,
  the same value the old code returned (the old readback also wrote
  `Term::Meta(m)` and evaluated it back to the unsolved head). Whatever
  happens to that value afterwards (the unknown is solved, frozen,
  resolved in a batch, or its solution taken back by an undo) happens to
  the identical value on main. Values holding a stale unsolved head are
  already the design: everything that looks at a value forces it
  (`force`, `conv`'s `solved_unknown`).
- **A solution that depends on `x`.** A solution is a closed value
  (`state/metas.rs`: "Solutions are closed values (functions of the
  variables in scope where the metavariable was created)"), so an unknown
  depends on `x` only through its arguments, and `Unchanged` looks through
  them. A kept `?m a b` with `x` in neither argument is right after `?m`
  is solved too: its solution applied to `a` and `b` doesn't mention `x`.
- **Solved unknowns** keep the old path in both places (the guard
  `meta_solution(m).is_none()`); the lane's test pins it for `refine_in`.
- **Non-application eliminators.** A spine holds only `App`, `J` and
  `Proj`; a stuck `match` or number case isn't an eliminator here (it is
  the unknown's, or a definition's, call). `Rebuild::head_applied` takes
  applications only, so a `J` or `Proj` on an unknown goes to `read_back`
  as before. `Unchanged::look` does now accept them under an unsolved
  unknown, as it does under a variable, and the argument is the same as
  for a variable: `try_project` pushes `Proj` on any neutral, and `J`'s
  stuck frames (`JForced`/`JCast` to `JMotive` to `JBase`) carry the head
  through untouched. Rule K's `ends_meet` is asked of the same ends, which
  `push_spine` looked through.
- **Glued and folded forms.** `substitution_reach` still turns an unknown
  down (its `_ => None`), and the new sentence in its doc says why:
  callers keep its answer across later solving. That is the right split,
  and it keeps the debug check in `refine_in` meaningful (`kept` never
  vouches for a value with an unknown).
- **`reread`/`reread_in`** (no `Unchanged`) take the `head_applied` path
  too. That is right: an unsolved head stays, and each argument is visited,
  so a solved unknown inside an argument is still replaced by its solution,
  which is what the index unifier needs.

Two places where the new code isn't the old code, both already allowed:

- **A glued call that steps at once** among an unknown's arguments is now
  kept as the call where the old code, reading the whole application back,
  stored its unfolding. This is the exception `Rebuild`'s and
  `Unchanged`'s docs already describe for constructors and variables'
  spines: it reads back folded as the same term and forces to the same
  value, so terms and hashes can't differ; only `quote_shown` could tell.
  Probe 4 below puts such a call in an unknown's arguments and prints the
  context with the unknowns still unsolved: the same text on both
  binaries. **[measured]**
- **Step and size counts fall**, which is the point. A `Budget::limited`
  probe that ran out on main can finish now, but only in bodies that were
  already paying the exponential cost (16 or more `let`s bound to
  `match`es).

A side effect I checked: `refined()` in `crates/elab/src/check/ctx.rs`
carries a variable's reach over when `Refined::unchanged` says it came
back as it was. A `let` holding an unknown now does, so its
`VarReach::Never` stays instead of being worked out again to `Never`.
That is the conservative answer and stays correct once the unknown is
solved (`substitution_reach` doesn't force, so it would still say `None`
for the stale head). **[read]**

## 2. Can it change today's programs?

Not that I can find. **[measured]**, main's release binary (built 11:08,
`29a8412f18`'s code) against the lane's (built 11:19 from `8861561729`),
`STITCHWORT_JOBS=2 nice -n 15 … check --no-cache --index`, comparing the
messages and the navigation index byte for byte:

| Probe | Shape | Result |
|---|---|---|
| 1 | `let`s bound to `match`es, a `List.replicate` in scope, a split with a type error and one with a hole; a split on the variable the unknowns are applied to | same messages |
| 2 | implicit type argument, three-constructor split, nested splits on variables the earlier `match`es mention, a lambda and an `Option` in scope, `let`-bound `match`es inside a proof, two holes and an error | same messages, same index |
| 3 | chain of 15 `let`s, split twice, a hole, two `byComputing` theorems | same messages, same index; 1.20 s to 1.05 s |
| 3 | the same with 24 `let`s | main: `E-RESOURCE` (over 2,000,000 parts); lane: checks, 2.2 s |
| 4 | a 3,000-element `List.replicate` among the unknowns' arguments, a hole and an error in the same body, so the goal prints the unknowns unsolved | same messages, same index |

Tests, each alone with `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2
nice -n 19 task test:one`, all passing:

- `stitchwort-core`, `rebuild::` and `/refine|substitut|unchanged|reach/`: 17 tests.
- `stitchwort-driver` `elaboration`, `nesting::`: 42 tests, 42 s.
- `stitchwort-cli` `running`, `examples::soundness_examples_fail_for_the_expected_reason`.
- `stitchwort-driver` `library`, `hash_stability::prelude`, `::examples`,
  `::projects`: unchanged snapshots (64 s).

These were release builds, so `refine_in`'s debug check didn't run; it
can't be affected (`kept` comes from `substitution_reach`, which is
unchanged).

## 3. The kernel

Untouched in effect, and `docs/core.md` needs no change. Two independent
reasons:

- The kernel refuses a term with an unknown (`check.rs:545`,
  `Term::Meta(_) => Err(malformed(cx, "unsolved metavariable"))`;
  `docs/core.md`'s term table says the same), so no value it makes has
  `Head::Meta`, and neither new case is reached. **[read]**
- Even if one were reached, the kernel's `Ev` has `NoMetas`, under which
  an unknown is an inert constant for good, and the new code returns what
  `eval(ρ, quote_folded(v))` returns there, node for node, by the argument
  in section 1. Soundness needs only that a kept value doesn't mention
  `x`, which `Unchanged` still checks through every argument. So this
  doesn't rest on the first reason holding at every position. **[argued]**

## Follow-ups (not conditions)

1. **Test coverage of the new path is one shape.** The lane's test builds
   explicit applications of one unknown and compares `refine_in` with the
   readback at depth 4. Worth adding to `rebuild.rs`, a few lines each:
   an implicit application (so a dropped `icit` would show), `reread` and
   `reread_in` on the same value (the `Readback::Unfolded` path), and an
   unsolved unknown applied to a solved one (the argument must come back
   as the solution).
2. **The two capped read-backs** SW-7351 named remain, as the lane says;
   they make long bodies slow, not wrong.
3. **A display finding, not this lane's** (main prints the same): in a
   body left with an error, a hole's context shows the unsolved unknowns
   raw, e.g. probe 4's `big: List (_a (Succ k) 0) := [_ (Succ k) 0, …]`
   and `x2: _type (Succ k) 0 := _ (Succ k) 0` for
   `let big := List.replicate 3000 7`. The element type and the elements
   of a list of literals are shown as unknowns applied to the context.
