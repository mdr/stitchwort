# SW-5770 review: a function `_` read from a later argument's type

Reviewed: `git diff cd9c49d92 aa4f2a1a5` on `lane/SW-5770` (Fable, 3 Dec 2026).
Lane binary: `.claude/worktrees/SW-5770/target/release/stitchwort`.
Compared against the main checkout's release binary (built 13:34, without the lane).

## Verdict: merge after fixes

The rule is sound in the case its doc comment argues (the unknown still in
the context it was made in), and nothing can get past the kernel. But one of
its three refusals can be bypassed, giving an ill-typed solution, and the
accept example does not test the change. Two fixes before merge, one
recommended, and four follow-ups.

### Fixes before merge

1. **The type refusal reads a stale type (probe H, confirmed).**
   `arguments_over_scope` checks that the unknown's recorded type doesn't
   mention a repeated variable by comparing de Bruijn levels. The recorded
   type is a value in the context the `_` was written in. When the `_` is
   under a lambda and that lambda is later applied to a different variable,
   the scope part of the spine is substituted but the recorded type is not,
   so its levels name whatever now sits at those levels. Probe:

   ```
   theorem lem ∀ (a: Type) (f: (b: Type) → a → Nat) (x: a): f a x = f a x := byComputing
   theorem foo ∀ (b: Type → Prop) (f: ∀ (x: Type) => b x): ∀ (u w: Type) => b w := u w => f w
   theorem bad ∀ (n: Nat): ∀ (u w: Type) (x: w) => pick w x n = pick w x n :=
     foo _ (t => (x: t) => lem t _ x)
   ```

   `?f` is made with `[n, t, x]` in scope, type `(b: Type) → t → Nat` (`t`
   at level 1). At the comparison the spine is `?f n w x | w x` and level 1
   is `u`, so the check passes and the trace shows
   `solved ?2 := x x4 x5 x6 x7 => pick x6 x7 x`: `x7: x4` used where an
   `x6` is needed. The elaborator catches it later, with a misleading
   message (`expected x, but this has type t`, pointing at the `x` of
   `lem t _ x`); main says "`_f` ... not worked out". The same staleness
   affects the "later scope variable" refusal, which goes by spine position.
   Without the substitution (probe G, `typeMentions` and `laterVar`) both
   refusals work.

   Fix: take the reading only when the scope part of the spine is still the
   variables the unknown was made over. Record their levels in
   `fresh_meta_of` (beside the type and arity) and return `None` when
   `spine[..scope]` differs. Add probe H as a reject example (expected: the
   "not worked out" mismatch) and correct the doc comment's typing argument
   to state the assumption.

2. **The accept example passes without the change (D3608).** All of
   `examples/accept/hole-function-applied-to-its-key.sw` checks on main's
   binary: in each case the other side is a call ending with the same
   arguments (`less key other`), which the existing trailing-arguments rule
   solves (trace: `solved ?0 := x => less`, and `x x => Nat.sub` for
   `lessPair`). The shape that needs the new rule has the key arguments not
   last, as `Pair.compareWith.time … p q Int.compare.time Int.compare.time`
   does. Probe F `plain` (`cost3 key other 7`) fails on main ("not worked
   out") and passes on the lane; add it, or one like it, to the accept
   example. Caveat: main has moved since the lane's base, so "passes
   without the change" was measured against main, not against cd9c49d92.

### Recommended

3. **Reject examples for the two typing refusals.** They are unit-tested
   only. Probe G gives both in source form (`typeMentions`: the unknown's
   type mentions the repeated variable; `laterVar`: the other side mentions
   a later scope variable). Both are refused today.

## The five questions

**1. Soundness.** No path past the kernel: the solution is an ordinary
term, checked like any other. Within the elaborator, the typing argument
holds when the unknown is in its own context. I checked it by hand for:
the repeated variable's type depending on earlier scope variables (fine:
those are not renamed, and a parameter type that depends on an earlier
parameter is either stable under substitution or the earlier argument is
itself repeated and renamed with it); later arguments whose types mention
the repeated variable (fine: their types come from the unknown's type,
which is closed over the parameters); a body mentioning a later scope
variable (refused, probe G and C2's route); proof and implicit arguments
(icits and marks are built as `solve` always built them; proof positions
are not compared). There is no universe polymorphism (`docs/core.md`), so
levels raise nothing. The hole is fix 1: the argument assumes the recorded
type and the spine speak of the same context.

**2. Wrong solutions.** The argument reading is never most general: no
solution of `?f … x … | x k = rhs` is. All solutions agree at this call's
own `x`; they differ where the call's other types apply `?f` to something
else. Probe F `scope` shows it: the goal needs `a b => cost3 key b 7`, the
rule picks `a b => cost3 a b 7`, and the error is `expected cost3 key 1 7 =
…, but this has type 8 = 8`, with no note that a `_` was guessed. On main
that program also fails ("not worked out"), so nothing accepted is lost,
but the message is worse (follow-up a). I found no program accepted on
main and rejected on the lane; one is possible in principle where a
comparison used to fail here and be settled by a later pass with a
non-convertible reading. I could not build one (probe I doesn't reach the
route).

**3. Determinism and order.** Deterministic for a given program: the
fallback is the last step of `compare_named`, inside a transaction, and
uses no iteration order. It is order-sensitive in the usual way (which
argument's comparison fails first), and it now pre-empts the later pass by
written arguments, which is what moved `lambdaBeforeHole`. Two things to
know: `applies_to_own_scope` tests for the shape anywhere in either type,
then unifies the whole pair with `solving_arguments` on, so other unknowns
in the pair may be solved by the trailing-arguments rule too; and the
solution is read from the other side as computed (weak-head form), so a
non-recursive wrapper is inlined (`Nat.sub` for `less`, `x => Some (x + 1)`
for `next`). Hashes then depend on how far that side had computed, which is
stable today but ties them to the evaluation strategy (follow-up b).

**4. Which reading wins.** Agree with accepting it. The two are
convertible, one example moved, the prelude did not. The written form
(`next`) is the better term (smaller, reads better in messages), so
follow-up b is worth doing, but it is not a reason to hold the merge.

**5. Tests.** The unit tests cover: the reading itself, that the plain
comparison still refuses, the other repetitions (both in scope, both
arguments, three times), a non-variable argument, and the three refusals.
Missing: the stale-context case (fix 1), an example that fails without the
change (fix 2), source-level examples of the typing refusals (3), and an
unknown with no recorded type (trivial). I did not run the unit tests or
any test command: the review used `check` probes only.

## Follow-ups to file

- a. **Diagnostics after a guessed reading.** When this rule solved a `_`
  and a later comparison fails, add a note naming the `_` and the reading
  taken (probe F `scope`).
- b. **Prefer the written form.** Read the solution from the other side as
  written (folded) before its computed form, or run the fallback after the
  pass by written arguments.
- c. **Pre-existing, on main too: stale recorded types elsewhere.**
  `STITCHWORT_TRACE_UNIFY=Probe.E.bad` panics on both binaries: `internal
  error: variable at level 4 read back with 4 in scope`, from
  `trace::compare` under `unify::learn_types` (`unify.rs` about line 3460),
  which uses the same recorded type out of its context. Without the trace
  the check ends in an ordinary mismatch, so only the trace is known to
  crash, but `learn_types` is using a type in the wrong context.
- d. **`docs/syntax.md`** says the `_` is found "as the function of both
  keys": true for the stuck `Pair.compareWith.time` call; for a
  non-recursive function the solution is its unfolding. Worth a clause once
  b is decided. I did not check that the changed `hasPointAtMost` example
  is covered by a test.

## Probes

Project: `/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/sw-5770-review/p`
(`src/Probe/*.sw`), each run with `check --no-cache Probe.N` on both
binaries.

| Probe | What | Lane | Main |
|---|---|---|---|
| A | the example's `lessTotal` | checks | checks |
| X | the whole accept example | checks | checks |
| F `plain` | key arguments not last (`cost3 key other 7`) | checks | not worked out |
| F `scope` | goal needs the scope reading | mismatch `8 = 8`, no note | not worked out |
| C, C2 | key's type depends on an earlier variable; cost function before and after the key | checks (trailing rule, `?f := c`) | checks |
| D, D2 | constant function | checks (`x x => 0`) | checks |
| G `typeMentions` | unknown's type mentions the repeated variable | refused | refused |
| G `laterVar` | other side mentions a later scope variable | refused | refused |
| H `bad` | G `typeMentions` under a lambda applied to another variable | **ill-typed solution taken**, misleading mismatch | not worked out |
| E `bad` | H with the stale level out of scope | refused; trace panics | same; trace panics |
| I | reading fixed by a later argument | `byComputing` error | same (not discriminating) |

## Working friction

- The brief said cd9c49d92 "is already on main"; `git merge-base
  --is-ancestor cd9c49d92 main` says it is not (SW-5747 is, by another
  merge). No time lost, but it means "without the change" could only be
  measured against main's binary, not the lane's base. A line saying which
  binary is the baseline would have helped.
- Probe files: parameter names must be lowercase (`(P: Nat → Type)` is
  `E-PARSE`). One wasted round, about a minute. The crib in
  `docs/syntax.md` could say so in its "Declarations" line.
- `STITCHWORT_TRACE_UNIFY` is the only way to see which rule solved an
  unknown, and it panicked on the first probe I needed it for (follow-up
  c). About two minutes to work out the panic was the trace's, not the
  lane's.
- I left the one permitted test command unused: I did not know whether the
  lane's worktree already had the `stitchwort-elab` test target built, and
  a build there would have written to a worktree the brief made read-only.
  A line saying whether test builds count as read-only would settle it.
