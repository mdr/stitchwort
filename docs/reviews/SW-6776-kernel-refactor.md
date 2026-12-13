# SW-6776 soundness review: kernel `infer_other` split

Reviewed: merge commit `36913841d` against its first parent, by reading the
diffs only (no builds, no tests). `HEAD` moved on during the review (two
board-only commits, nothing under `crates/core` or `crates/elab`), so the
commit is pinned by hash here.

## Verdict: sound refactor

The kernel accepts exactly what it did before. No check is dropped,
weakened or reordered, every error path still errors with the same code and
message, and every term form reaches the same checker. No concerns in the
kernel; two harmless observations in the elaborator.

## Kernel: `crates/core/src/check.rs` (the only file changed in `crates/core`)

`infer` itself (line 256) is untouched: it still charges the nesting budget,
handles `Loc`, in-scope `Var`, `App` and `Data`, and sends the rest to
`infer_other`.

**Dispatch (`infer_other`, line 412).** Compared arm by arm with the old
single match:

| Form | Before | After | Same? |
|---|---|---|---|
| `Loc`, `App`, `Data`, in-scope `Var` | back to `infer` | back to `infer` (same two arms, same guard `*ix < cx.level()`, still first) | yes |
| `Pi` | inline arm | `infer_pi` | body identical |
| `Ann` | inline arm | `infer_ann` | body identical |
| `Let` | inline arm | `infer_let` | body identical |
| `Eq(Some ty)` | inline arm | `infer_eq_typed` | body identical |
| `Eq(None)` | inline arm | `infer_eq` | body identical |
| `J`, `Proj`, `Quot` | calls | same calls, same arguments; the functions only gained `#[inline(never)]` | yes |
| `Ctor` | two guarded arms, then the shared `E-CANNOT-INFER` arm | `infer_ctor` | equivalent, below |
| out-of-scope `Var`, `Def`, `Sort`, `Nat`, `Chars`, `Meta`, `Lam`, `Refl`, `Case`, `NumCase` | inline arms | `infer_leaf` | bodies identical |

- The variants are disjoint except for `Var`, whose in-scope guard still comes
  first, so arm order can't change which arm a term takes.
- `infer_leaf`'s match has no wildcard: the compiler checks it covers every
  `Term` variant. Its `unreachable!` arm lists exactly the forms
  `infer_other` dispatches itself, and `infer_leaf` has one caller (line
  425), so the panic can't be reached. `infer_leaf`'s `Term::Var(ix)` arm has
  no guard, but only out-of-scope variables arrive there.
- `infer_ctor` has one caller (line 424), which passes only `Term::Ctor`, so
  its `let … else { unreachable!() }` can't fire.

**The extracted bodies.** Each is the old arm, moved, with the dereferences
(`*icit`, `*given`) done at the call. Checked specifically:

- `infer_pi`: `check_type(dom)?`, `settle_mark`, `eval`, `bind`,
  `check_type(cod)`, `unbind(1)` before the `?` on the codomain's result (so
  the context is restored on an error, as before), sort `Sort::pi(s1, s2)`.
- `infer_let`: `check_let_value(…)?`, `infer(body)`, `unbind(1)` before `?`,
  the same `skip` and mark.
- `infer_eq`: the `E-CANNOT-INFER` fallback to inferring `b` first is
  unchanged, including that any other error is returned as it is.
- `infer_ann`, `infer_eq_typed`: the type is checked, evaluated, then the
  terms checked against it, in the same order.

**Constructors (`infer_ctor`, line 562).** The one place the code was
rewritten rather than moved. Before: two match guards, each looking the
data type up (`get_data(*d)` and `get_data(DataId(d.0))`: the same lookup,
`d` is a `DataId`), then falling to the shared `E-CANNOT-INFER` arm. After:
one lookup and a three-way match.

| Data type | Before | After |
|---|---|---|
| no parameters, no indices | `check(term, Data d [])` | same |
| no parameters, indices | constructor-index bounds check, `check_ctor_fields`, result indices evaluated | same statements, same order |
| has parameters | `E-CANNOT-INFER` | `E-CANNOT-INFER` (the `_` arm) |
| unknown data id | both guards false, `E-CANNOT-INFER` | `None`, the `_` arm: `E-CANNOT-INFER` |

The error's code, message and label are the same text.

**Not changed:** `check`, `check_type`, `check_let_value`, `settle_mark`,
conversion, evaluation, universe checks, and the bodies of `infer_j`,
`infer_proj` and `infer_quot` (attribute only). The nesting budget is still
charged in `infer`, once per level; the extra call per level
(`infer` → `infer_other` → `infer_pi`) is not charged, as `infer_other` wasn't
before.

`docs/core.md` needs no update: nothing the kernel accepts changed.

## Elaborator (`crates/elab/src/{check.rs,lib.rs,matching.rs}`), glanced

All extraction, same order of steps. What I checked:

- `check` (check.rs:7646): the probe note and membership lint before, the
  three error notes in the same order (`explain_default`,
  `hidden_function_note`, `mismatch_note`), the two notes after.
- `check_special`: computation mode, then "may perform", then
  `name_unknown_type`, in that order; `comp_special` and `performing_special`
  return `None` exactly where the old code fell through.
- `check_value_against`: the logic forms are still tried before the lints
  are noted; the tuple, constructor and record "reading" arms moved the
  guard's test and the arm's body into one function called from the guard,
  and it returns `None` exactly when the old guard failed, so a failed guard
  still falls to the same later arms; the five tactics still go through
  `inside_proof` then `lift_proof`.
- `matching.rs`: `bind_usual` is the old block with `return Err(e)` for the
  fatal cases and `*exprs = named` for the rename; `bind_as_written` reports
  "unchecked" before the caller restores the snapshot, as before.
- `lib.rs` `check_tree`: `check_absurd` tries `empty_case`,
  `refute_equation`, `empty_data_case` in the old guard order, then
  `E-NOT-EMPTY`; the error builders are moved text.

Two observations, neither a concern:

1. **`ctor_head` is now called twice on the constructor path**
   (check.rs, the `(Expr::Var | Expr::App, Value::Data | Value::Pi)` arm:
   `ctor_head_of`, then `ctor_head_against`, which ends in
   `.expect("a constructor at the head")`). Between the calls only
   `returns_computation` runs. `ctor_head` reads the local scope and the
   global names, neither of which that changes, so the second call returns
   what the first did and the `expect` can't fire. The side effect is one
   more `cx.e.note_name(name)` for the same name, which the old code also
   did twice whenever the "reading" guard above had run first.
2. **In the reading arms, an error from `check_inner` or `backward` is now
   raised from inside a match guard** rather than from the arm's body. It
   propagates with `?` either way, so the result is the same.

Nothing here changes which terms the elaborator produces.

## What this review did not do

No build, no tests, no run of the soundness examples: reading only, as
briefed. The elaborator diff was read once through, not statement by
statement as the kernel was.
