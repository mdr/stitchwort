# SW-6039 review: soundness of the convertible fix trial

Reviewed `main...lane/SW-6039`, `crates/core/src/value.rs` and
`crates/driver/tests/projects/lint_fix.rs`, read only (10 Dec 2026).

**Verdict: safe to merge as is.** I found no way for the change to make
two bodies with different meanings compare equal. One latent hazard is worth
a one-line fix (finding 1): it isn't reachable from the shapes the
elaborator emits today, as far as I can see. The rest is hardening and one
missing test.

## What I checked (the brief's questions)

1. **"Every way of finishing is a Done" is enforced.** `strip_done` returns
   `Some` only for `Done e` (a `Comp` constructor with index 0, checked by
   registry id), a `case` whose every present branch strips, a `let`
   (substituted), an annotation, `(λ… body) args` where `body` strips, and
   `bind (Done v) next` / `bind (let x := e; Done v) next` where `next v`
   strips. Anything else is `None`, and every recursive call uses `?`, so one
   failing branch fails the whole strip. Brief example: old `case o { Some x
   => Done x; None => fail "a" }`. The `None` branch is `App(Def fail, …)`,
   which gives `strip_done(Def, 1)` and so `None`. So old doesn't strip, and
   both sides fall back to the unstripped walk (value.rs:7604-7607). There,
   leaf `fail "a"` (a `Call`) against `Done …` is not `conv`, so the trial
   refuses. A branch that calls a helper returning `Comp`, a `Var` of type
   `Comp`, or `bind (Call …) k` also gives `None`.
2. **`bind` is checked by id**: `registry().is_def(Builtin::Bind, id)`,
   and `Done` by `is_data(Builtin::Comp, d)` with constructor index 0, which
   matches `type Effect.Comp … | Done | Call` in `std/core/Effect.sw`.
   `bind`'s first clause is literally `| Done x, next => next x`, so the
   rewrite is δι-reduction. On arity, see finding 2.
3. **Shifting and substitution.**
   - `bind (let x := e; Done v) next` builds `App(next↑¹, v)` under the
     binder, then instantiates `e`. `next` is shifted with cutoff 0 into the
     `let`'s scope, `v` is already there, and `instantiate` lowers the rest.
     This is correct.
   - The `Let` field order (name, A, v, b, …) is read correctly in all three
     places.
   - In `walk_open`, the lambda inlining pushes the arguments in order
     (last argument = `Var 0` = innermost lambda), unchanged from before. The
     body may now also be an `App`: that is still a plain β-step, and each
     argument is still guarded by `has_case_inside`.
4. **One side stripped, the other not:** impossible. Only `(Some, Some)`
   swaps both, and anything else keeps both originals (value.rs:7604-7607).
   Whichever path is taken, each rewrite is meaning-preserving on its own
   side, so a mixed comparison would also be sound.
5. **Different failure messages or failing paths:** a body with any failing
   path never strips. The unstripped walk compares the `fail` leaves by
   `conv` on the evaluated `Call` values, whose payloads (the messages)
   differ. The new test's second loop covers exactly this ("no big number"
   to "another"), and `Some (n+1)` to `Some (n+2)` as well.

The direction that matters: every rewrite here has the form "t ≡ Done s", so
`s₁ ≡ s₂ ⇒ t₁ ≡ t₂` holds without even needing injectivity. Injectivity
only matters for completeness.

## Findings

### 1. Medium (latent): `walk_open`'s `let` rule substitutes without the scrutinee guard

**Location:** `crates/core/src/value.rs:7451-7456` (lane branch).

`walk_open` calls `App(next↑, v).instantiate(g, value)` directly. `strip_done`
goes through `let_body`, which refuses when the `let` variable is a
`case`/`NumCase` scrutinee and `value` isn't a variable. `walk_open` doesn't.
`Term::instantiate` only `debug_assert`s this
(`crates/core/src/term.rs`, `instantiate`: `if ix > depth { ix - 1 } else {
ix }`). In a release build a `case` on the substituted variable keeps index
`depth`, which after lowering names the next variable out: a silently
wrong term, not an error.

**Reachability:** it needs a `Case` on the `let` variable inside `v`.
Usually `has_case_inside` then stops the walk before anything is
evaluated. The one path that walks it is the following. `next` is a
partially applied `bind … comp` (it has the right type, `a → Comp`), so
`next v` is again a `bind` with `v` as the continuation. `comp` is
`Done w`, and `v` is `z => case <let var> …`. The lambda inlining then
walks the `case` against the wrong environment slot. That is contrived,
and the elaborator doesn't emit it today as far as I can see, but it is the
one place the new code can build a wrong term silently.

**Smallest fix:** use the guard that already exists:
```rust
Term::Let(_, _, value, body, _, _) => match done(body) {
    Some(result) => let_body(g, &Term::App(Rc::new(next.shift(g, 1, 0)?), result, Icit::Explicit), value)
        .map(|t| (*t).clone()),
    None => None,
},
```
`None` means no rewrite, which only refuses.

### 2. Low: `bind` is matched by its last two arguments, not its arity

**Location:** value.rs:7438 and 7555.

`let [.., comp, next]` also matches an under-applied `bind`. With 5
arguments, `comp` is the type `b` and `next` is the real `comp`. This is
harmless today, because the "comp" slot is then a type or `res`, never a
`Done` constructor, so no rewrite fires. But the safety comes from that
accident, not from a check. Both sites sit at result position (`args == 0`
in `strip_done`), where a well-typed `bind` has all 6 arguments.

**Fix:** require `args.len() == 6` (the registry signature is `[op] [res] [a]
[b] comp next`), or read the arity from the registry.

### 3. Low (robustness, not soundness): `let` substitution in `strip_done` has no size budget

**Location:** value.rs:7547-7549 and 7563.

Each `let` is substituted eagerly. A chain like `let a := e; let b := a + a;
let c := b + b; …; Done r` doubles the term at each step. `instantiate`
charges only `budget.nesting` (depth), not `step`, so twenty-odd such lets
could stall `lint --fix` well before the operation budget notices. Nothing
false comes out of this: on error it returns `None`. But it can hang.

**Fix:** call `g.machine.budget.step()` at the top of `strip_done` and give up
(`None`) on an error. Or substitute only when the variable is used at most
once and otherwise leave the `let` alone, since `walk_open` evaluates the
leaf anyway.

### 4. Low: a test is missing for the brief's question 1

The new test refuses a changed message and a changed result. It doesn't
cover a rewrite that removes a failing path. Suggested addition to the
second loop:
`("None => Fail.fail \"no big number\"", "None => 0")`. Old doesn't strip
(the `fail` branch) and new does, so the bodies fall back to the unstripped
walk, where `Call` is not `conv` to `Done 0`. It should be refused. This
pins the one-sided fallback described under question 4.

## Not reviewed

How `term_diff.rs` picks `k`, or the rest of the trial (unchanged). Errors
from `conv_open_bodies` come out as `.unwrap_or(false)` there
(term_diff.rs:436-444), so every `?` in the new code refuses.
