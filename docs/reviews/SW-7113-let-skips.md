# SW-7113 review: a run of nested lets decides its skips bottom-up

Reviewer: Fable, 16 Dec 2026. Branch `lane/SW-7113`, commit `ddfeabb27`
(`crates/core/src/check.rs`; line numbers below are the branch's).

**Verdict: sound, merge.** Nothing blocking. Each `let`'s `skip` is the
same boolean as before (`erased || !body.mentions(0)`), by the argument
below; two should-fix items are about tests, and neither needs to hold the
merge.

## 1. What `skip` can affect

`skip` is computed after the `let`'s type, value and body are checked, from
the checked body. Nothing in checking reads it: it isn't in the context,
`Ctx::define` doesn't see it, and the kernel's own evaluation ignores it
(`value.rs:2606` reads it only while `erasure.active()`, which is a run,
not a check). So a wrong `skip` can't make the checker accept an ill-typed
term. It is read in four places:

- `value.rs:2606`, running with erasure: a `let` wrongly marked skipped
  would give its body the placeholder where it reads the value: a wrong
  run (`run`, `test`), not a wrong proof. A `let` wrongly not skipped only
  costs time.
- `value.rs:7760` (`congruent`, comparing stuck trees): two lets with
  different flags are "not congruent". A wrong flag could only refuse.
- `value.rs:9451` (`same_term_layer`) and `value.rs:8807` (`shape_hash`):
  term identity for caches; a wrong flag could cause a miss, and a
  consistent wrong flag nothing.

The content hash ignores the flag (`docs/core.md`, the `Let` row). So the
claim "hashes unchanged" doesn't depend on this change being right, and
the hash snapshots can't detect a wrong flag: the unit test and runs do.

## 2. `free_levels` against `Term::mentions`

`mentions` (`term.rs:990`) is `subterms().any(Var(i) | Case(i, ..) |
NumCase(i, ..) with i == ix + binders)`. `free_levels` (`check.rs:666`)
walks the same `subterms()` with the same three patterns, so every term
form, binder count and `Loc` is handled by the one shared walker
(`for_each_child`, `term.rs:1017`): `Let`'s type and value under 0, its
body under 1; a `Case` branch under its `names.len()`; `NumCase` arms
under 0. There is no second traversal to drift.

`i.checked_sub(binders)` is the index outside the term, `ix`; the level is
`depth - ix - 1`. For a body at `depth = level + 1`, index 0 is `level`,
which is `mentions(0)`. An index at or past `depth` (ill-scoped) is
dropped; a checked term has none.

## 3. Level arithmetic

In `let_term` (`check.rs:628`), `level = cx.level()` after `unbind(1)`, so
it is the level of this `let`'s own variable, and the body lives at depth
`level + 1`.

- Not asked: `skip = erased || !free.contains(&level)` where `free` is the
  body's set at depth `level + 1`: index 0 of the body. Right.
- Asked, no set handed up: `free_levels(&body, level + 1, ..)`, the same
  set computed directly. Right.
- Then `free.remove(&level)` (the own variable; its presence is "used"),
  and the type and value added at depth `level`, the context they are
  checked in (`check_let_value` checks both before `define`). The result
  is the free levels of the whole `Let` at depth `level`, which is depth
  `level_outer + 1` for the `let` around it. Right.

Levels are absolute, so a set needs no shifting as it passes outward, and
a `Loc` between two lets changes nothing.

## 4. The hand-off

**The flag can't leak.** `let_link` is set in exactly two places
(`check.rs:601`, `:910`), each immediately before `infer(cx, body)` /
`check(cx, body, ..)`, only when `body.strip_loc()` is a `Let`, and each is
followed unconditionally by `cx.let_link = false` (before the `?`). Between
the set and the inner `let`'s `mem::take` the only code that runs is
`check` → `check_form`'s `Loc` arm (the budget's nesting count, forcing the
expected type, saving the span), or `infer`'s `Loc` arm → `infer_other`:
none checks another term. An error there returns to the setter, which
clears the flag. The inner `let` takes the flag before `check_let_value`,
so lets inside its type or value see `false`. So "asked" is true exactly
for a `let` that is the direct body (under `Loc`s) of the `let` that set
the flag.

**The set can't go stale.** An asked `let` that returns `Ok` returns
through `Loc` arms (which can't fail after the inner result is `Ok`) to its
parent, whose next steps are `let_link = false`, `unbind(1)`, `result?`
(`Ok`) and `let_term`, which takes `let_free`. An asked `let` that fails
never sets it. So `let_free` is `Some` only between an asked `let`'s return
and its parent's `let_term`; it is never left behind by an error, by a
`let` inside a value, or between two calls on one `Ctx` from the
elaborator. `Ctx` isn't cloned anywhere in `crates/core`.

**The `Weak` check** (`check.rs:635`) is therefore defence in depth, and
it is a correct one: the body's `Rc` is made fresh in `let_term`
(`:658`), the `Weak` keeps that allocation so the address can't be reused,
and the comparison is by pointer against the body `Rc` of the `Let` the
parent actually got back. A match means the parent's body is the `Let`
that this `let_term` call built, at the parent's `level + 1`. On a
mismatch the parent falls back to walking.

## 5. Fallbacks

- Not asked and nothing handed up: `!body.mentions(0)`, the old code.
- Asked and nothing handed up (the run's last `let`, or an erased, unasked
  `let` breaking the run): `free_levels` over the body, once.
- An erased `let` that wasn't asked doesn't ask its body (`link_body`
  needs `asked || !erased`), so a run under it starts afresh at the next
  `let` that isn't erased. Right, and no extra walk.

Every path yields the `mentions` answer; the paths differ only in cost.

## Probes

Both binaries (`before`, `final` in the lane's scratch folder):

- A block mixing used, unused, shadowed and proof lets, a `let` whose type
  mentions earlier lets (`let h2: a = b + 3 := byComputing`), a lambda and
  a `match` over earlier lets: checks on both, steps identical (`Probe.g`
  2532, `Probe.main` 1935, `Probe.t` 364), `run` prints the same
  (`p = 24, q = 26`), and the `byComputing` theorem about it holds on both.
- The shape where the old code exited early (each `let` read by the next,
  the lane's `l2000`): kernel 16.6 ms before, 16.6 to 16.7 ms after, three
  runs each. The full walk with set inserts that replaces the early exit
  doesn't show.

## Should fix

- **S1. Only `infer_let` is unit-tested** (`check.rs:6205`, `:6236`):
  `infer_closed` on a closed chain never reaches `check_form`'s `Let` arm
  (`:907`), which carries a second copy of the five-line protocol. Either
  wrap the chain so it is checked (`Ann(chain, ty)`, or under a `Lam`
  checked against a `Pi`), or put the take/link/clear sequence in one
  helper both arms call.
- **S2. The equality test's chain is narrower than the claim**
  (`chain`, `:6171`): every type is closed, and nothing mentions a
  variable through `Case` or `NumCase`. One `let` whose type mentions an
  earlier `let`, and a last body that is a `Case` on one, would cover the
  two halves of `let_term` (`:656`, `:657`) and the two other patterns of
  `free_levels` (`:670`) that the test doesn't reach now. Low risk, since
  the walker is shared with `mentions`.

## Nits

- **N1.** `let_free`'s doc (`check.rs:116`) explains the `Weak` but not
  the invariant that makes it never matter (set only by an asked `let`,
  taken by its parent's `let_term` straight after). Saying so would help
  the next reader more than the address argument.
- **N2.** A silent fallback is a silent return to quadratic. In
  `let_term`, a `debug_assert!` that a `let` which linked its body got a
  set back would catch a later change that breaks the hand-off in the
  `check` arm, where the linear test doesn't look (S1).
- **N3.** `tests::walked(body.subterms().count())` (`:644`) walks the body
  a second time in test builds only; fine, but it makes the counter's
  unit "nodes a `mentions` could walk", not nodes walked (it ignores the
  early exit). The doc on `WALKED` could say so.

## Findings outside this change

- The elaborator, not the kernel, dominates these probes: 2,000 nested
  lets take about 4.5 s to elaborate and 17 ms in the kernel; 3,000 take
  about 17 s. That is quadratic or worse in the block's length, on both
  binaries. Worth a ticket if SW-2021 doesn't already cover it.
