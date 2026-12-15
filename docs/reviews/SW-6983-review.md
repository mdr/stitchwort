# SW-6983 review (Opus, 14 Dec 2026): needs rework (the memo only)

Hidden equation below let … else for arithmetic, byComputing, omitted proof fields. unread_scrutinees, bounded reads and the byComputing rewrite can merge once the memo is fixed. Lines on lane/SW-6983.

1. **High: memo ignores the goal** (matching.rs:2815-2823, 2863-2875). Keyed by scrutinee span + enclosing equations in scope; the same match is re-checked against new goals (cases' by_body, cases.rs:978, at every split node). Root fails with no wants → memo `failed=(_,[])`; at a leaf a split fact + hidden equation would succeed (main retries and accepts) but the lane returns the first error: an acceptance becomes a rejection. The `named` shortcut (2818) mirrors it: a different term, or E-MATCH-MOTIVE. Fix: key by goal (quoted goal from normals) or save/clear wanted_equation around by_body and similar loops; test a cases body needing the retry only at a leaf. Check distinct matches never share a first-unnamed-scrutinee span (desugared let … else, clause lambdas).
2. **Medium: named matches with uncomputed scrutinees change on the first pass** (check.rs:2780-2790, 2826-2850): `refined_again` tries them before any failure, so byComputing in a recovered attempt (cases body) can succeed earlier with a different term. Limit unread candidates to retries, or accept and record knowingly.
3. **Low:** whole-goal rewrite by a literal/constructor normal form (check.rs:2844) can abstract a `0` inside a type → ill-typed motive (fatal). Skip needles whose normal form isn't neutral.
4. **Low:** `self.eval` outside within_read_steps (2725-2735, 2752-2756); move inside.
5. Cost acceptable (347k vs 18k only on rejection); add a branching tree case (two inner matches per level, depth 6).
6. Undo fine.
7. The `failed` shortcut's note uses an earlier context's `elsewhere` (2870): nested rejected chains' text may differ from main's; snapshot one.

Tests to add: cases body needing the retry only at a leaf; a rejected nested chain with its error snapshot; issue 2 term stability.

## Re-review (15 Dec, rework 4a3747f5d): merge with one small fix

(a) Issue 1 fixed (key: match span, first unnamed scrutinee span, goal and hypotheses printed; matching.rs:2820-2835, 3011). A printed-key collision (goals differing only in hidden implicits) can still turn an acceptance into a rejection (never a wrong acceptance); rare: ticket. (b) `%tested` after E-MATCH-MOTIVE (matching.rs:3489) still puts uncomputed scrutinees in unread_scrutinees: a different checked term in a narrow case; ticket. (c) Learning key computed after the first way's arms, before restore (2890-2891): stored key can contain metas the lookup never sees, so the memo may never match (cost only). Fix before merge: compute once before `first` (2843).
