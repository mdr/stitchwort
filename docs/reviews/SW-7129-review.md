# SW-7129 review: `infer_closed` refuses a `case`

Fable, 19 Dec 2026. Reviewed: `e74bfba08a` on `lane/SW-7129`.

## Verdict

**Merge.** No counterexample: nothing the elaborator hands to
`infer_closed` holds a `Case` or `NumCase`, by reading the code and by 84
expressions and 51 goal searches that give the same output on the branch's
binary and on main's, with no `E-MALFORMED` on either. The change only
refuses more, so it can't make the kernel accept anything new. core.md's
text is right.

One small follow-up, not blocking: the kernel fuzz test now stops 786 of
its 3,000 random bodies at the walk, before the term rules see them (finding
3). One line restores that. The brief's worry about
`cleared_marks_are_derived_again` doesn't hold: it compared 120 bodies
before and compares 120 now.

## 1. Narrowing: can an elaborated term reach `infer_closed` with a case?

No.

**Callers.** Outside tests, `check::infer_closed` is called three times,
all in `crates/elab/src/lib.rs`: `check_proof_glued` (line 2072),
`check_proof_at_glued` (2150) and `infer_expr_glued` (2194). Nothing in the
driver, CLI, LSP, `rt`, `js`, `native` or `web` calls it directly; they
reach it through these:

| Surface | Elaborator entry |
|---|---|
| `stitchwort eval`, the REPL, the playground (`web/src/lib.rs:489`) | `infer_expr` / `eval_expr` |
| `stitchwort run` of an expression or project function (`driver/src/run.rs:264`, `463`) | `infer_expr_to_run`, `infer_expr` |
| type-of (`cli/src/main.rs:7911`) | `infer_expr_type_only` |
| `search --at`, the editor's "Search for a proof" (`driver/src/search_at.rs:689`, `705`) | `check_proof_at`, `check_proof` |

Each of the three runs `self.lift(&key, false)` and then `self.finish`
(zonk) before the kernel call, as a definition's elaboration does.

**Where the elaborator builds a `Case`.** I went through every construction
site of `Term::Case` / `Term::NumCase` in `crates/elab/src` (about 70).
They fall into four groups, none of which leaves a case in an expression's
own term:

- *Bodies of generated definitions*, admitted with `define_group`:
  `derive.rs`, `derive_induct.rs`, `decreasing.rs`, `time.rs`,
  `equations.rs` and `equations/induct.rs`, `partial.rs`, `opaque.rs`
  (`refl_tree`, the `f.unfold` proof), `shared.rs:268` (a shared field's
  accessor), `tailrec.rs`, `run_lets.rs` (run bodies).
- *Trees inside a draft* (`lift::draft` / `draft_with`), which becomes a
  helper definition: a `match`'s tree (`check_case_tree`,
  `check_num_case_tree`, `families.rs`), an `if` and a guard
  (`matching.rs:1461`, `1572`), `decide_match.rs`, and the two motives
  that tactics build as cases: `cases::family` (`cases.rs:2863`, the
  different-constructors refutation `cases` and `auto` use) and
  `literal_facts::prove` (`x ≠ lit` from a catch-all's mark). Both put only
  the helper's call under the motive's lambdas.
- *An empty case for an impossible arm* (`empty_data_case`,
  `families::empty_case`, through `impossible_case`): returned raw, but
  only into a tree that is itself a draft's body, or in `check_flat` under
  a guard, where it is drafted on its own. The one raw return there is in
  errors-only mode (`check_for_errors`, `deletable`), whose term is thrown
  away.
- *Rebuilding a term that already has one* (`zonk.rs`, `unify/fold.rs`,
  `saturate.rs`, `cache/codec.rs`).

`matching::in_tree`, which compiles a `match` into the enclosing tree
instead of lifting it, is called only for an equation's right side
(`lib.rs:7579`, `equations.rs:3306`, `7076`), never from `infer` on a bare
expression.

Two places put something back inline, and neither holds a case:
`lift::inline_proof` leaves a lifted *proof* where it was written (the
`literal_facts` proof is one: its motive is `y q => helper y`), and
`goals::close_over` wraps a goal's proof in the snapshot's binders, which
are only `Lam` and `Let` (`SnapBinder`), even when the goal sits inside a
`match` arm. Terms read back from values (`quote_folded`, metavariable
solutions) can't hold a case either: a stuck tree reads back as its
definition's call, and a bare stuck case was the panic.

**Probes.** Branch binary (built 18:23 from the changed `check.rs`; it
contains the new message, main's doesn't) against main's, each with its
own std. Files are in the lane's scratch folder, not committed.

- `stitchwort eval FILE EXPR`, 84 expressions: lambdas whose body is a
  `match` on constructors, numbers, characters, texts, `Int`s, nested
  patterns, two scrutinees, guards, `match h:`, a `match` on a `let`
  variable and under a `let`, pattern `let`s, clause lambdas, `if`, a
  record update, absurd `()` on `Void`, `Fin 0` and `Red = Green`; proofs
  by `byComputing`, `arithmetic` (with hypotheses, and inside a `match`
  arm), `algebra`, `cases` (splitting a `Bool`, an `Option`, a three-way
  type, and closing from `Red = Green`), `byFacts`, `byDecision` for
  `m ≠ 3`, `n ≠ 5` and `t ≠ "ab"` in a catch-all arm (the mark-only proof
  that stays inline), and an `[auto]` argument there. 50 are accepted and
  34 fail for reasons of mine (syntax, an import, an undecidable goal).
  Output identical on both binaries; no `E-MALFORMED`, no panic.
- `search --at FILE --goal N`, 17 goals in three modes (plain,
  `--simplest-first`, `--lemmas`): goals at the top of a theorem, inside
  `match` arms on a constructor and on numbers, under a `let`, with
  hypotheses `n ≠ 0`, `c ≠ Red`, `h: b = True`, `v: Void`, and program
  goals. The tactics closers (`cases`, `arithmetic`, `algebra`,
  `byDecision`, `byComputing`) and lemma applications are each "checked by
  the kernel" through `check_proof_at`. 45 of the 51 runs find closers
  (goal 12 has none; there is no goal 17). Output identical; no
  `E-MALFORMED`.

Not probed: `omega`/`ring` certificates beyond the above (they are
applications of `Omega.prove` / `Ring.proveNat`, no case), the LSP and the
playground (same entries), and the example suites, which the verifier and
Overmind run.

## 2. Soundness

Strictly safer. `infer_closed` now returns `Err` early or calls the same
`infer` on the same term with the same fresh context, so the set of terms
it accepts only shrinks. It adds nothing to the environment in either
version.

The walk with no tree, `case_only_in_tree(term, false)`:

- a `Case` or a `NumCase` met with `in_tree = false` returns `false` at
  once;
- `Loc` passes `in_tree` on, here always `false`;
- every other form pushes all its children with `false`.
  `Term::for_each_child` covers every variable-holding form: `Pi`, `Lam`,
  `Let` (type, value and body), `App`, `Ann` (both sides), `Data`, `Ctor`,
  `Quot`, `Eq` (its optional type too), `J`, `Proj`.

So a case is refused wherever it stands: under the first lambda (where a
definition's tree would be), under a nested `let` (SW-7128's shapes), in an
annotation's type, in an argument. That is what core.md says. The new test
covers a `Case` and a `NumCase` under one lambda, `Loc` wrappers, and an
applied lambda; a case under a `let` isn't in it, but the walk treats `Let`
like any other form, and `rejects_a_case_under_a_let` covers the same walk.

Two things to know, neither a problem:

- The walk runs before type-checking, so an ill-typed hand-built term with
  a case now reports `E-MALFORMED`, not its type error.
- The panic at `value.rs:4795` is still reachable through `check`/`infer`
  with a caller's context. core.md says so. The elaborator's own such calls
  pass terms read back from values, which hold no case.

## 3. Test coverage

**`proof_masks::cleared_marks_are_derived_again`: nothing lost.** With a
temporary print (not committed) the test saw 120 bodies (60 names, two
sides), none with a `Case` or `NumCase`; the old rule (`check::infer` with
`Ctx::new`) and the new `infer_closed` both accept all 120. The `let Ok(..)
= … else { continue }` and its comment "A body with a case tree is checked
only as a definition's" were already on main and skip nothing today. If a
case-tree body is added to `CASES` later it would be skipped silently; to
cover one, bind the entry lambdas in a `check::Ctx` and call `check::check`
on the tree, as `a_match_on_a_let_variable_keeps_that_let` now does.

**`fuzz::the_kernel_never_panics_on_random_terms`: some lost.** Counts
from the default seed, 3,000 cases:

| Bodies | Count | Old `infer` | New `infer_closed` |
|---|---|---|---|
| no case | 2,214 | 419 accepted | the same 419 |
| with a `Case` | 786 | 0 accepted, all walked by `infer` until refused | all refused by the walk, `infer` not run |

So no accepted body is lost, but the term rules are no longer fuzzed for
panics on the 786 bodies with a case. `define_def` still sees a case-tree
body only when the random type declares, 43 of the 786. To restore it, add
beside the `infer_closed` line:

```rust
let _ = check::infer(&mut check::Ctx::new(&p.g.ev(), span()), &body);
```

That is the old `infer_closed` exactly. I ran it on all 3,000 as part of
the count and it didn't panic.

## 4. core.md

Correct and complete for the change.

- Definitions, step 3: says which entry refuses (`check::infer_closed`),
  what (`Case` or `NumCase` anywhere), the code, that it is before
  type-checking, why (no call to stay folded as), that the elaborator
  never builds one, and that `check` and `infer` with a caller's context
  still accept one. All match the code.
- Terms table, `Case` row: "never in a type, nor in a term checked on its
  own" is right; the `NumCase` row's "only appears where `Case` may"
  carries it over.
- No other place in core.md mentions `infer_closed` or the bare-term rule.

## What I ran

- The two eval probe sets and the goal-search set, on both binaries.
- `proof_masks::cleared_marks_are_derived_again` and
  `fuzz::the_kernel_never_panics_on_random_terms`, once each, with
  temporary counting prints, both passing (1.2 s and 0.2 s); the prints
  were reverted (`git status` clean before this file).

Not run: the lane's new `rejects_a_case_in_a_bare_term` and the moved
`a_match_on_a_let_variable_keeps_that_let` (read only), and
`examples::soundness`.
