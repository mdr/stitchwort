# SW-2230 review: one site for a repeated non-plain call

Reviewer: Opus paper lane, 15 Dec 2026. Commit reviewed: b5661bb00.

**Verdict: merge with small fixes** (two optional wording fixes below; no
correctness problem found).

## What the change touches

`Site.made_for` and the lookup at the top of `template`'s `Term::App` case
(`crates/elab/src/decreasing.rs:2222-2229`, recorded at `2389-2403`). Only
`cong`, which builds the `%respects` proof (`F r1 = F r2` given `e`), uses
`template` and `sites`; the decrease obligations (`%proofN`) are elaborated
elsewhere and are untouched.

## 1. Is the sharing correct?

- **Binders.** `sites` is a local of one `cong` call (`2135`). `template`
  never goes under a binder: `Term::Lam` is refused (`2405`), `let` is
  zeta-reduced first, and the only way into a lambda is a congruence
  callback or a `match` branch, which each call `cong` again with a fresh
  `sites` and `leaf.under(k)` (`2581`, `2087`). So every term recorded in
  one `sites` list sits at the same de Bruijn depth, and `same_term`
  (syntactic, modulo `Loc`, `crates/core/src/value.rs:8982`) is the right
  equality: equal terms there denote the same thing. A call inside a lambda
  and one outside can't share a site.
- **Same rewriting.** A site's proof and template depend only on the term
  and `leaf` (the span only feeds error messages), so two identical terms
  would get identical templates anyway. Reusing the first template means at
  every step of the `J` chain both copies are in the same state (all `Pre`,
  `Hole` together, all `Post`), which is exactly what keeps `Decidable p`
  and `p` in step. Sites made between the two occurrences get indices that
  both copies agree on, since the copy is the same `Tpl`.
- **Recording point.** `made_for` is set after the extra arguments
  (`args[used..]`) are templated, so the stored `Tpl` is the whole `t`, and
  a term can't be found inside itself. Plain calls keep their existing
  dedup path (`made_for: None`).
- Minor, no action: the reused template carries the first copy's `Loc`
  wrappers into the second position of the proof term. Conversion ignores
  `Loc`; at worst a kernel error inside `%respects` would point at the first
  copy.

## 2. Termination obligations

Unaffected: sharing is in the `%respects` congruence proof only. Each
recursive call's decrease proof is part of the elaborated call (`r1 y p`),
so the two copies of a condition carry the same `p`; nothing is skipped.

## 3. Narrowing (D3688) and hashes

No narrowing: the change only adds a cache hit, never a new refusal. But
the sharing also applies to identical non-plain calls the user writes twice,
not only to an `if`'s two copies. Probe (accepted on the branch):

```
(if i + 2 ≤ n then twice n (i + 2) else 0) + (if i + 2 ≤ n then twice n (i + 2) else 0) + twice n (i + 1)
```

On `main` that is two `Cong` sites; on the branch one. Both proofs are
valid (independent `+` operands stayed well typed when rewritten apart), but
the `%respects` term, and so its hash, changes for any existing definition
with such a repeat. The lane reports no snapshot moved, so none exists in
the hashed corpus; a std/AoC definition could still move, which is fine
(migration cost doesn't count) but worth expecting if Overmind reports a
hash diff.

## 4. Docs and example

- `docs/syntax.md:1526`: "a recursive call in the condition of an `if` whose
  branches call it too" is now accurate: the refusal at `decreasing.rs:2486`
  fires only when the `if` goes through its congruence lemma, which needs a
  branch mentioning the call. The line runs past the paragraph's width;
  reflow it (small fix).
- The error text at `decreasing.rs:2486` still says "a recursive call in an
  `if`'s condition", now broader than the rule. Suggest "a recursive call in
  an `if`'s condition when its branches call it too" (small fix; would move
  the reject example's expected message only if it pins the text, which it
  doesn't: it expects `E-DECREASING`).
- `examples/accept/decreasing-call-in-value-condition.sw`: the comment says
  what's true, covers named and unnamed conditions, and the test exercises
  both. The reject example's header (`examples/reject/decreasing-call-in-condition.sw`)
  still says a call in a condition "isn't supported yet"; reword to "with a
  call in a branch too" to match.
