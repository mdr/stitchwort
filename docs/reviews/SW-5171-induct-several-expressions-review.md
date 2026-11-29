# SW-5171 review (f.induct for a `match` on several expressions)

Reviewer: Opus, paper review of `git diff main...lane/SW-5171`, read against
docs/proposals/function-induct-scrutinee.md §3 (D3810). No builds or tests run.

## Verdict: merge

No blocking findings. Nothing in this diff decides what a principle says.
The cases' premises are the equations' binders (SW-1074), taken unchanged.
Everything the lane wrote builds *proofs* of those premises: `tuple_proof`,
`alt_refute`, the `typed` let types in `alt_leaf`. Those proofs are bound by
`let` inside the proof term (induct.rs ~2359), so a wrong choice in any of
them gives a term the kernel rejects, or a skip. It never gives a
statement that is stronger or weaker than intended.

## Findings

1. **Not blocking. Duplicate columns can cause a needless refusal.**
   induct.rs, `alt_refute`, the `col` lookup (`(0..x.scruts.len()).find(...)`,
   about line 2410 in the lane's file). A catch-all's equation is matched to
   the *first* column whose expression is `same_term`. For `match x, x with`,
   if that first column isn't split at the leaf (`nodes[0].kids[k] == None`)
   but the second one is, the loop `continue`s and may end in a skip, although
   the other column would refute it. The result is still sound: either
   column's equation `x = v` is a true fact, so any proof built from it is
   valid. It is also not a narrowing, because no principle existed for this
   before. Fix: try every column with the same term (or prefer a split one
   whose value clashes). Worth a small backlog ticket. Q1's other half, the
   variable order, is right: `parse_pat` and `values` both walk the pattern
   left to right, depth first, and `order`/`placed` puts each value at its
   binder's position. `seen.len() == vars` plus the `contains` check rules out
   a repeated or missing variable.

2. **Not blocking. "First from the last" can't pick a wrong equation.**
   induct.rs `alt_refute` loop (`for i in (0..neq).rev()`). The premise is
   `(vars) → e1 = p1 → … → en ≠ pn`. Refuting *any* one equation gives
   `Void`, and so proves the whole premise. Which equation the loop picks
   only changes the proof term, never the statement. The index bookkeeping is
   consistent: `own = base + j + nv + i`, the equation proof is
   `Var(neq - 1 - i)`, and the lambdas go over `nv + neq` binders, `under = j
   + nv + neq`. `clash` compares against `patterns[i].1` taken from `here`,
   whose loose variables are wildcards there (`ctor_of` on a `Var` fails), so
   the extra `i` binders don't matter. The worst case is a skip where some
   other equation would also have failed to clash.

3. **Not blocking. The one-expression path builds the same terms.**
   I compared it before and after:
   - `Pat::Node{ROOT,[p]}` with `nodes = [root, column]`: `agrees`, `pat_at`
     and `unsplit` all pass through the root to node 1 exactly as they
     reached the old node 0.
   - `node_proof` for node 1 takes `scruts[0]` as its target, as the old
     root did.
   - `values` recurses through `kids[0] = Some(1)`.
   - `alt_refute` forces `col = Some(0)`, and its data and args come from
     node 1 (`args_at = depth`), the old `x.data_args`.
   - The variable-order check is kept by the `several ||` filter, and the
     big-literal, type and constructor-arity skips are unchanged.
   - `typed_equations` runs only when `scruts.len() > 1`.
   - The hidden lemmas are numbered the same (`alt_sub` runs in the same
     per-constructor loop).
   - No `g.data(ROOT)` is reachable: `alt_descend` handles `ni == 0` and
     `node_term` is never called on the root.

   This agrees with the hash snapshot, which only gains lines.

4. **Not blocking. A corner of `hyp_parts` that only changes how the code
   reads.** induct.rs `hyp_parts` (~line 3040). `nv` is now "after the last
   binder that isn't an equation", not "all but the last binder". Take a
   one-expression premise whose pattern binds an equality-typed field
   (`(v) → (h: v = c) → e = ⟨v, h⟩ → Void`). Then `h` is counted as an
   equation, `neq = 2`. The term built is identical when the last equation
   clashes: `Var(0)`, `nv + neq` lambdas, the same `under`. Otherwise the
   loop tries `h`'s type, whose left side is a variable of the premise's own,
   not a pattern variable. The `i < vs.len()` filter throws it out, and the
   result is the same skip as before. No change in what is accepted, but a
   one-line comment there would help.

5. **Not blocking. No narrowing (D3688).** Before this change, every
   several-expression `match` was refused ("isn't split by stage 2a"). The
   one-expression path refuses nothing new (finding 3). `walk` and `bits` go
   from refused to stated. The hash snapshot adds lines and moves none. The
   SW-5170 wording changes in the module doc and the comment at ~1065 are
   rewording only.

6. **Not blocking. Spot check of the pinned statements.** `three`'s
   `eq2Alt3`, with premise `∀ k, snd = Succ k → fst ≠ None`: by the order
   rule this alternative's leaves are (col0 = Some _), where the last
   equation clashes, and (col0 = None, col2 = Zero), where the loop falls
   back to `snd = Succ k` and clashes there. Both are proved by the loop as
   written. `pairs`'s `eq2Alt3` leaves out alternative 1 correctly, because
   `None` and `Some` are apart in column 1 (that is the equation's choice).
   The names `fst` and `snd` for columns 0 and 2 of a three-expression
   `match` come from SW-1074's equations, not from this lane. They are odd
   to read, and could get a backlog ticket about naming the equation
   variables.
