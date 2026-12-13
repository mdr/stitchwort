# SW-6792 review: `algebra` reads an unfolded `Nat` product back as the product

Branch `lane/SW-6792`, commit 45edd1acb. Reviewed by reading the code (paper lane: nothing built or run).

**Verdict: merge with fixes.** The reading is correct. Every case of `repeated_sum` gives a side whose evaluation converts with the goal's side, with no off-by-one. The work stays linear. One fix is needed before merging (finding 1): the retry in `counted_ring` reruns the whole tactic without undoing the first attempt, which breaks the rule in `undo.rs`. That gives a narrow but concrete way for `algebra` to refuse a goal it accepted before (D3688). The rest is small.

## Answers to the brief's questions

**1. Correctness.** The `Nat.add` and `Nat.mul` definitions are in `std/core/Data.sw:19,31`. `Nat.mul (Succ m) n = n + Nat.mul m n`, and `Nat.add` recurses on its first argument. The kernel also has rule R3, `m + 0 → m` (`core/src/nat_add.rs`).

- **Copy end.** The sum `a + (a + … + a)` has `c` additions; `repeated_sum` returns `copies = c`, and the reading is `NMul (NNum (c+1)) a`. `Nat.mul (c+1) a` unfolds to `a + (… + Nat.mul 1 a)`, and `Nat.mul 1 a = a + 0 = a` by R3. That is `c + 1` copies, nested to the right exactly as in the goal. No off-by-one.
- **Times end.** The sum `a + (… + m * a)` has `c` leading copies, and the reading is `NMul (Succs(c).wrap m) a`. That is `NSucc m` when `c = 1`, and `NAdd (NNum c) m` otherwise. `c + m` evaluates to `NatAdd(c, m)`, and `Nat.mul` peels exactly `c` copies off it before reaching `Nat.mul m a`. No off-by-one. A folded `k * x` tail (where `m` is a literal) gives the number `c + k`, which is folded `Nat.mul (c+k) x` again. The unifier unfolds that one step at a time against the goal's sum: linear.
- **A tail that is itself a sum of copies.** The loop in `repeated_sum` absorbs it: every `add(a', _)` with `a'` alike counts. A run of copies that ends in neither `a` nor `m * a` (the Other case) goes through `NatStep::Sums`. The rest of the chain is then read by the ordinary loop, so a later run starts its own count. A left-nested `(w + w) + w` is read as `NAdd (NMul 2 w) w`. The products only ever come from right-nested chains, and `Nat.mul` unfolds to right-nested chains. So the brief's worry, a product whose unfolding nests differently from the goal's sum, cannot arise: the shape of the reading is taken from the goal.
- **Unknowns and implicit arguments.** `same_value` is `identical` (`core/src/value.rs:8838`): exact structural equality with no evaluation, implicit arguments included, and solved metavariables not looked through. It can only say "alike" for convertible values. Where it says "different", the run just stops, which is conservative. A copy that is a bare metavariable still reaches `read_nat` and gives `Unknown`, as before.
- **Conversion cost.** In the motivating case, the reading evaluates to `Nat.mul (571 + t) w`, the goal's own call, so conversion is syntactic. That is where the 175 → 65 ms comes from. I found no case where the product reading makes conversion asymptotically worse. The worst case is a folded `k * x` against a written-out sum, which costs one unfolding per copy, the same as the old reading's copy-by-copy comparison.
- **Where a product reading can fail to match.** Only while R3 is off, which is before the prelude binds `Nat.addSucc`. Then `Nat.mul 1 a` is `a + 0`, stuck, so a Copy reading does not convert. The library's `Ring.mul (const k) p` normalising differently from repeated `Ring.add` would also fail, but I saw no sign of that. Both fail with E-ALGEBRA-INTERNAL, which the retry is for.

**2. Acceptance (D3688).** See findings 1 and 2. Errors other than E-ALGEBRA-INTERNAL end the attempt as before. The first attempt raises them in the same places the old code did: `force` failing in `repeated_sum` is a force the old reader also did. No new `unreachable!` or panic is reachable. The attempt with products off reads exactly what the old reader read (`Sums` pushes the same `NatLink::Add(a)` links). So the only new ways to refuse are the side effects of the first attempt (finding 1) and the budget (finding 2).

**3. Cost.** Linear. `repeated_sum` returns the `rest` after the run, and `read_nat`'s loop continues from there, so no link is walked twice by the walk. Each add node is forced twice (once in `repeated_sum`, once in `read_nat_link`'s `unfold`). But `force_now` returns a call's kept unfolding (`value.rs:1271`), so the second force is cheap. The `same_value` calls cost O(size of the summand) per link, and the reader pays that anyway to read it. They are uncharged, so they cannot exhaust the step budget. On the retry path the cost doubles, plus the facts are elaborated twice (finding 1). That path only runs where the old code would have given the same result, so it only matters near the budget (finding 2).

**4. Code quality.** The comments mostly say why. The names read well. The new test fails without the change: the old proof terms were about 580 deep, and the test asserts under 100. Findings 3 to 6 are small.

## Findings

### 1. Medium: the retry doesn't undo the first attempt (`crates/elab/src/ring.rs:143-146`)

```rust
match ring_goal(cx, expr, expected, true) {
    Err(d) if d.code == INTERNAL => ring_goal(cx, expr, expected, false),
    result => result,
}
```

`undo.rs` says: "The unifier isn't atomic: a comparison that fails part-way keeps the solutions it made before failing. So anything that tries one way and, if it doesn't work, another, runs the first inside a transaction." This retry has no transaction. Two things carry over from the first attempt:

- **The facts are elaborated twice.** `ring_goal` elaborates every fact in `algebra [h1, h2]` with `settled_fact` (`ring.rs:207`: `infer`, `insert`, `settle_rule`). The metavariables, queued checks, noted goals, navigation types and lint facts from the first round stay alongside those of the second. Take a fact with an implicit argument or `_` that only the hypothesis matching settles. The first attempt's copy of that unknown is no longer connected to anything that will solve it. If it isn't solved, the declaration can end with an unsolved-unknown error that the old code never produced, which is a refusal.
- **Partial solutions stay.** Both failure checks in `emit` use `cx.unify` (`ring.rs:2034`, `2126`). That is `Ctx::unify` (`check.rs:1238`), the raw, non-transactional unifier. A product-shaped statement that fails against the goal partway through can leave metavariables in the goal solved, and the second attempt then works against them.

Both need the first attempt to fail with E-ALGEBRA-INTERNAL, which in practice means the R3-off window, or a fact containing unknowns. So this is narrow, but it is exactly the pattern the module forbids.

**Fix.** Take a `crate::undo::Snapshot` before the first attempt and restore it before the retry:

```rust
let snapshot = crate::undo::Snapshot::take(cx);
match ring_goal(cx, expr, expected, true) {
    Err(d) if d.code == INTERNAL => {
        snapshot.restore(cx);
        ring_goal(cx, expr, expected, false)
    }
    result => result,
}
```

`transaction` doesn't fit as it stands, because it also restores on ordinary errors, which would change what an E-ALGEBRA failure leaves behind.

A cleaner alternative: elaborate the facts once, and loop only the reading and `emit` over `products` in `[true, false]`, with the snapshot around `emit`. That also removes the double elaboration from finding 2.

### 2. Low: the retry spends the budget twice (`ring.rs:143-146`)

Running out of resources is never undone or refunded (`undo.rs` module doc). A goal whose first attempt ends in E-ALGEBRA-INTERNAL now pays for two full attempts, including elaborating the facts twice. Before the change it paid for one. So a goal that needs more than about half the remaining budget, and whose product reading fails to match, can now run out where it didn't before. Only goals in the R3-off window qualify, as far as I can see. The second alternative in finding 1 halves the extra cost. No other change is needed.

### 3. Low: the retry is untested, and its comment doesn't say when it fires (`ring.rs:141-142`, `1047-1052`)

I can find only one way for the first attempt to fail: `Nat.mul 1 a` stuck at `a + 0` while R3 is unbound, before the prelude binds `Nat.addSucc`. If `algebra` never runs there, the retry is dead code. If it does run there, nothing exercises the retry.

Do one of the following:

- Name the case in the comment ("the `Copy` reading needs R3, `m + 0 → m`, which is off until the prelude binds `Nat.addSucc`").
- Add a test that reaches the retry, for example a `#[cfg(test)]` switch that makes the first attempt fail, then asserts the old term is produced.

The `SumEnd::Copy` doc says "`a + 0`, which is `a`" without saying that this rests on R3. It should.

### 4. Low: the proof term now depends on a shortcut that can be switched off (`ring.rs:1068`)

`same_value` returns `false` whenever `set_shortcuts_disabled(true)` is in force (`value.rs:8784`; built under `test` or `feature = "reference"`). Until now, that switch only changed how fast verdicts came, never what the elaborator built. With this change, elaborating with shortcuts off gives the old 580-deep proof term and different hashes. Today's users (`proof_masks.rs`, `proof_equivalence.rs`, `conv_shortcut.rs`) switch it on only around `conv`, so nothing breaks now.

Either:

- compare with `identical`'s unconditional form (a `pub fn` that ignores the switch, documented as part of the result rather than a shortcut), or
- add a line in `same_value`'s doc that `algebra`'s reading depends on it.

The first is better.

### 5. Nit: `repeated_sum` forces `a` again on every call (`ring.rs:1084`)

`force(&g, a.clone())?` sits in the guard of the last arm, so it runs once per call, for every add node read, whenever `rest` isn't trivially `a`. The cost is cheap: a kept unfolding. But hoisting it out of the loop, or computing it only when `same(&rest)` and `same(&forced)` both fail, reads more clearly.

The `loop { let end = match … { … continue; } … ; return … }` shape is also harder to follow than a `while let` over the copies followed by a single classification of `rest`.

### 6. Nit: `read_repeated_sum` repeats an arm (`ring.rs:1650-1652`)

The arms `_ if !self.products` and `SumEnd::Other` return the same thing. Fold them into one early return:

```rust
if !self.products || matches!(end, SumEnd::Other) { … }
```

### 7. Note: the test covers only the 571-copy shapes (`crates/driver/tests/elaboration/nesting.rs:1143`)

The test checks the two motivating shapes, `(571 + t) * w` (Times, with `c > 1`) and `571 * (n * n)` (Copy). Small, cheap cases would cover the other branches:

- `w + t * w = (t + 1) * w`: Times with `c = 1`, which gives `NSucc`.
- `w + w * 3 = 4 * w` with a folded `k * x` tail, and its mirror `w + 3 * w = 4 * w`.
- `w + (w + v) = 2 * w + v`: Other, through `Sums`.

Each is a one-line `algebra` theorem that is expected to succeed, so it guards against an off-by-one in a branch the current test doesn't reach. The hash snapshots already cover some of these indirectly through std, but not by name.

## Not checked

- I didn't run anything. The measured numbers in `docs/testing.md` (27,419 → 12,917 nodes, 175 → 65 ms) are the lane's.
- I didn't check whether any of the 55 std definitions whose hashes moved now takes longer to check. Per question 1, none should.

## Working friction

- The brief's line references were accurate and the questions were well aimed, so this lane had little friction.
- One thing cost a few minutes: whether `x + 0` computes. The answer, R3, is in `core/src/nat_add.rs`, not next to `Nat.add` in `std/core/Data.sw`. A one-line comment by `Nat.add`'s definition pointing to `nat_add.rs` ("the kernel also computes on the second argument") would have saved the search. About 3 minutes.
