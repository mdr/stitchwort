# SW-6971 review (Opus, 14 Dec 2026): needs rework

Stage 4c: an unnamed match and let … else give their equation to [auto] arguments.

1. **Exponential re-elaboration, no bound (high)** — matching.rs:2808-2831. A chain of `let … else` lines each wanting its equation re-runs inner retries at every level: 2^d elaborations on success, 3^d on failure; no budget (undo.rs T1 only in letter). Fix: per-declaration memo of match spans found to want the equation, so later elaborations go named first (linear). A cap, if added, errors (D2543).
2. **Unbounded unfolding of every goal (high)** — 2927, 2934. `quote_unfolded` on every ground obligation before the mentions-scrutinee test, for every unnamed generalised match. A closed large goal (AoC 2020 day 11 `settle plan 1000`) can exhaust steps (sticky) → E-RESOURCE where it used to check; size error swallowed without `recovered(cx)`; scrutinee re-unfolded per obligation though `p.targets.normals` holds it. Fix: test on the goal as written first, or within `within_read_steps`/READ_STEPS with `recovered`; pass `normals`.
3. **"No term changes" has gaps (medium)** — 2918-2925. "Can't prove now" ≠ "can't prove at declaration end" (solve_obligations resumes queued checks, settles rows, defaults literals first). A hypothesis with unsolved unknowns in its type could make the end proof succeed; the retry instead adds the equation binder to a program that already checked. Fix: also skip obligations whose context types (`ob.types`) hold unsolved metas.
4. **Errors propagated with `?` (low)** — 2912, 2923, 2815, 2823: map non-fatal errors to "skip".
5. **Extra auto searches spend budget (low)** — 2942; fix 1 limits it.
6. **Retry acceptance broad (low)** — 2826 checks all scrutinees incl. named; conservative; document.

Undo correctness looks sound (Snapshot covers metas, obligations, drafts, queued checks, steps; equation_wanted handled by take_wanted; third pass rebinds None).

Tests to add: obligation mentioning the scrutinee but provable without the equation (pin hash); `viaNamed` (match h: written out) hash equals `viaMatch`; nested match with both levels wanting the equation; let … else chain depth ≥ 4 as a cost regression; two scrutinees; a decreasing definition; reject with an obligation mentioning outer and inner scrutinees. Check or cite the syntax.md claim that arithmetic/byDecision/byComputing get the equation below let … else.
