# SW-7128: does the kernel accept a `Case` under a `Let`?

Fable, 16 Dec 2026. Base: `4749121d1` (SW-7122 merged locally).

## Verdict

**Sound, and on spec for definitions.** No definition, run body or cached
body with a `Case` or `NumCase` under a `Let` gets into the kernel:
admission refuses each with `E-MALFORMED`, before type-checking. No kernel
change is needed, and SW-7122 can be pushed as it is.

What SW-7122's test shows is narrower: the kernel's *term rules* (`check`,
`infer`), called on a bare term through `check::infer_closed`, don't ask
where a `case` is. That is true of a `case` anywhere in a bare term, with or
without a `let`, and was true before `Let` existed. It proves nothing false;
its one bad outcome is an internal-error panic (below).

The ticket's second claim is wrong: `rejects_a_case_under_a_let` did not
fail by an out-of-scope index. Its body is `\n. let m := n; case #1 …`, and
under the `let`, index 0 is `m` and index 1 is `n`, in scope and a `Nat`.
It was refused for the position, as its name says. It only compared the
code, so that wasn't visible; it now checks the message too.

## Where it is enforced

`check::case_only_in_tree(term, in_tree)` (`crates/core/src/check.rs`). A
`Case`/`NumCase` is allowed only where `in_tree` holds: the body after its
entry lambdas (`body.peel_lams(def.arity)`), and the top of each branch.
`Term::Loc` passes `in_tree` through; every other form, `Let` included,
pushes its children with `in_tree = false`. So a `Let` ends the tree, as a
lambda, an annotation or an application does.

Every way a term enters the kernel's environment calls it:

| Entry | Call | Refusal |
|---|---|---|
| `define_def`, `define_group` (`admit_group`) | body, `in_tree` | "`case` may only appear at the top of a definition" |
| `admit_trusted_group` (check cache) | body, `in_tree` | the same |
| `set_run_body` (`run_body_shape`) | body, `in_tree` | "a run body with a `case` outside its case tree" |
| `declare_def`, `assume`, `retype_def`, `admit_trusted_def/stated/unproved` | type, not in a tree | refused anywhere |
| data declarations and constructors, checked and trusted | every type, not in a tree | refused anywhere |
| `add_validator`, `add_field_validator` | the decision, not in a tree | refused anywhere |

The walk runs before any body is type-checked, so `check_case`'s comment
"A case is never under a `let`, so nothing's pending here" holds for
definitions.

Not covered: `infer_closed`, and `check`/`infer` called with a context of
the caller's making. The elaborator uses `infer_closed` for `check`
expressions and expressions to evaluate or run (`crates/elab/src/lib.rs`,
three calls, each after `lift`), and its own contexts while elaborating.
None of these adds anything to the environment.

## Experiments

New tests in `crates/core/tests/it/let_term.rs`, all hand-built (the
elaborator lifts every `match`, so the surface can't produce these):

- `rejects_a_case_under_a_let`: `\n. let m := n; <match>` with the match a
  `Case` and a `NumCase`, on `n` (index 1) and on `m` (index 0); and
  `\n. case n | Zero => 0 | Succ k => let m := k; <match on m>`. All five
  shapes are well scoped and well typed, and all are refused with the
  position message. Controls: the same matches with no `let` are accepted,
  and so is a `let` at a leaf.
- `rejects_a_case_under_a_let_in_a_run_body_and_a_trusted_body`: the same
  body through `set_run_body` and `admit_trusted_group`, both refused.

A probe (run, not committed) on the bare-term path, `f = \n. let m := n;
case m | Zero => 7 | Succ k => k` annotated `Nat -> Nat`:

- `infer_closed` accepts it.
- `f 0` evaluates to 7 and `f 3` to 2: a `case` whose scrutinee is a
  constructor or a number takes its branch wherever it stands.
- Reading the lambda back (`quote`), which evaluates the body with `n`
  unknown, panics: "internal error: a case outside a definition's case tree
  got stuck" (`value.rs`, `stuck_tree` with no call to fold).
- `let a := 3; case a | Zero => Refl | Succ k => Refl` against `3 = 0` is
  refused (`E-REFL`); against `3 = 3` it checks. The goal is a value in
  which `a` is already 3, so refining `a` in a branch changes nothing in it,
  and a dead branch can't be used to claim something about the live value.

## If one were accepted: what would it touch?

This is hypothetical for definitions; it matters for the relaxation let.md
§A.5 mentions (a `Let` above a `Case` on a parameter) and for judging the
bare-term path.

- **Typing.** A `let` slot has no variable level, so `check_case`'s
  refinement finds no occurrence of it in the goal or the context to
  rewrite: types were computed with the value in place. Branches are then
  checked knowing less than they could (the goal isn't refined), which is
  incomplete, not unsound. I found no way to a false equation.
- **Termination.** `termination.rs` gives a `let` variable exactly its
  value's relation, and a `Case`'s fields inherit the scrutinee's
  (`source = param.or(smaller_than)`). A match on a `let` of a freshly built
  value has no source, so its fields have no relation and a recursive call
  on them is refused. The fresh-wrapper invariant (abilities.md) would hold
  through a `Case` on a `let` variable by this bookkeeping, not only by the
  position rule. Not tested: no definition can get that far.
- **Evaluation and conversion.** In a definition the machine would run the
  tree with the call to fold on, and a stuck `case` on a `let`'s neutral
  value would leave the call folded. The residual-tree comparisons and
  "rigid head" reading (core.md, the equality rule) assume a scrutinee is a
  parameter or a field; they would need review before any relaxation.
- **Erasure.** A `let` is skipped when running if nothing mentions its
  variable. The scans count a `Case`/`NumCase` scrutinee as a mention
  (`Term::mentions`, `force_mentioned`, `let_free`; SW-7113, SW-7122).
  Without that, a skipped `let` under a match on it would run the match on
  the placeholder: a run against proof disagreement. This is what
  `a_match_on_a_let_variable_keeps_that_let` pins down.
- **The machine (`crates/rt`) and JS.** Both see only admitted bodies, run
  bodies and elaborated expressions. The JS generator already builds
  `Let`-above-tree terms of its own after the kernel (inlining a group
  member binds its parameters with `Let`s, `codegen.rs`), and its `tree`
  handles a `Let` above a `Case`; it computes those `Let`s' skips with
  `Term::mentions`, which counts scrutinees.

## Recommendations

1. **No refusal to add; keep the spec's rule.** core.md now says where the
   rule is enforced (Definitions, step 3) and that the term rules alone
   don't enforce it; the `Let` row points there.
2. **SW-7122's test stays**, with a doc line saying why it is a bare term:
   the recorded `skip` must be right for whatever the term rules accept.
3. **`rejects_a_case_under_a_let` is strengthened**, not replaced (above).
4. **Optional hardening, a ticket of its own:** make `infer_closed` refuse
   a `case` anywhere (`case_only_in_tree(term, false)`), so the stuck-case
   panic can't be reached from a term the kernel accepted. Not done here:
   it is about every bare term, not `Let`; it would need the bare-term
   tests that use a `Case` (SW-7122's among them, in `let_term.rs` and
   `check.rs`'s unit tests) moved onto `infer` with their own context; and
   whether any elaborated expression relies on it can only be shown by the
   example suites, which a lane doesn't run. The risk it removes is a panic
   from an elaborator bug, not an unsoundness.
5. **Before relaxing the rule** (a `Let` above a `Case`): review the
   residual-tree comparison and `check_case`'s `force_all` comment, and add
   must-reject termination tests for a match on a `let` of a fresh value.
