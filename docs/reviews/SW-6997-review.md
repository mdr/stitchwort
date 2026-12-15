# SW-6997 review: `cases` substitution reaches refined earlier hypotheses

Reviewed: 54a38f8ad on `lane/SW-6997` (Opus paper lane, 15 Dec 2026).
Code read: `crates/elab/src/cases.rs` `substitute` (3076-3370) and its
caller (847), against docs/reviews/SW-6995-telescope-audit.md. Probes: the
lane's release binary on two variants of the new example (below).

**Verdict: merge.** No blocking findings; two small optional follow-ups.

## 1. Fixpoint and ordering

- The fixpoint (cases.rs:3147-3162) is a closure of "type mentions `x` or a
  reached level" over every level but `x` and the fact. It terminates
  (`reached` only grows, bounded by `n`) and is complete: a pass in level
  order catches every forward chain at once, and a further pass is needed
  only per backward edge a refinement made. Sorting it (3163) is cosmetic:
  `reached` is only used with `contains` and as the source of `needed`,
  which is itself sorted before ordering.
- Placement is unchanged and is what makes the widening safe. `needed` is
  ordered by the "lowest ready level" loop (3198), which checks only
  dependencies among the copies. Everything not copied (including every
  level before `x` that isn't reached) is an original, bound before all
  copies in both the motive (copies at `n + 2 ..`) and the base (at
  `n ..`), so a copy can never be placed before something it needs. For a
  copy of a level before `x`, the same loop applies: in the new example
  `hp: p [i, ..r]` is ready only once nothing else needed is pending,
  exactly the SW-6995 case.
- Cycles: the ready loop finds none ready and the candidate is skipped
  (3204), so an uncaught cycle can't produce a term. I could not build a
  cycle from ordinary splits: a split's fields have types over the split
  variable's parameters, which are bound before the variable, so a field
  never mentions a hypothesis whose type mentions that variable. The
  bail-out stays as a guard.
- `x`'s own type `a` and the other side `t` are still checked against the
  bigger `reached` (3164-3172). That is the right guard for `a`: `z: a`
  is bound before the copies in the motive, so `a` mentioning a copied
  hypothesis would be ill-scoped.

## 2. Narrowing

`cases` is a tactic, not a proved tool, so D3688 doesn't apply as such;
the question is whether a proof that checks today can stop checking.

- **F1 (theoretical, no action needed now).** A candidate is now skipped
  when `t` (or `a`) mentions a hypothesis bound before `x` whose type a
  split refined to mention `x`. Before, that hypothesis wasn't reached, so
  the candidate was tried and its motive left the hypothesis as an
  original. That old motive is well-typed only if no copy's type uses the
  hypothesis at a type that depends on `x`; where it was well-typed the
  old substitution worked and the new code tries the next candidate, then
  the other closers. For `t` to mention such a hypothesis it must contain
  a proof term about `x` (a value carrying a proof, `t = f hp` with
  `hp: P x`), which a split's injected equations essentially never yield.
  I found no such case and expect none in the repo; the verifier's `cases`
  examples are the check. If one ever turns up, the gentler guard is to
  refuse only when `t` mentions a *needed* level, not every reached one:
  an original that isn't copied stays in scope under the J and `t` may
  name it.
- **F2 (behavioural widening, low risk).** Where before `needed` was empty
  and the goal didn't mention `x` (3208, candidate skipped), a visible
  earlier refined hypothesis now makes `needed` non-empty, so the
  substitution fires and commits: the case continues in `node` (3322) and
  `apply_guarded` and the splits at this node no longer run first. The
  inner node runs the same pipeline with strictly more information (the
  copy with `t`, `x`'s name aliased to `t`), so I expect no lost proofs.
  Probe `notInGoal` (goal `False`, only `hp` mentions `i`, a hypothesis
  `no: ∀ m ys => p [m, ..ys] → False`) fails with the lane binary, the
  substitution's note showing; but its Note 1 says `cases` doesn't apply
  `no` at all, so it almost certainly fails on `main` too. Not confirmed
  on `main` (the probe budget was two); the orchestrator can run the probe
  file there in seconds if it wants certainty.
- **Motive size.** Extra copies add Π binders to the motive and parameters
  to lifted helpers (as in `onEdge`). Each copy's type is the original's
  with `x` replaced, so it is well-formed under the ordering above; there
  is no limit on binder count that one or two more would hit.
- Probe `twoRefined` (two refined earlier hypotheses `hp`, `hq`, goal a
  conjunction of both refined with `k + 1`) checks with the lane binary.

## 3. Cost

- Every type is now read on each `substitute` call that has a candidate
  (3130-3138), but only after the early returns for no facts and no
  variable-sided candidates, so most nodes pay nothing. Before, the reads
  started after the earliest candidate `x`, which in practice is already
  most of the context, so the extra reads are the hypotheses before the
  first `x` (the theorem's parameters, usually small types). Each read is
  `cx.quote_folded`, bounded by `READ_STEPS` and `FOLDED_NODES`
  (check.rs:15105-15116), with the as-written fallback.
- The fixpoint is O(passes × n × |free| × |reached|) through
  `Vec::contains`; passes is 1 plus the number of backward edges, so 2 in
  the common case. On a context of a few hundred levels that is
  microseconds next to one read-back. **F3 (optional):** a `Vec<bool>`
  indexed by level for `reached` would make it linear; not worth a lane
  unless a profile shows it.

## 4. `onEdge`

The source of examples/accept/cases-goal-sides.sw is unchanged; only the
hashes of `onEdge` and its `%match4`-`%match7` change
(library__hash_stability__cases-goal-sides.snap). That matches the
commit's account: the record split's hidden equation `s = { row, column }`
is bound before the fields, its type mentions the field substituted, so it
is now reached; it is needed because a later copy or the goal mentions it,
so the lifted helpers take it as a parameter. Statement and the other
theorems' hashes are untouched. Harmless.

## Tests seen

- New example examples/accept/cases-substitute-refined-earlier.sw and its
  hash snapshot: fails before (per the lane), passes after.
- The verifier should run the `cases-*` accept examples and their
  hash_stability snapshots, plus `facts-refined-earlier-hypothesis` and
  `cases-refined-earlier-hypothesis` (SW-6995's tests on the same paths).
