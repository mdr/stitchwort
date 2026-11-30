# A proof talking about the program's clause lambda (SW-5213)

**Status:** design note, 30 November 2026, for Matt's decisions D3812
and D3813. Nothing built.

**Summary.** AoC 2018 day 3 had to pull a clause lambda out of
`solvePart2Pairwise` into a named `def isApart`, because the proof
couldn't refer to the program's lambda: `match c: numbered.find (match |
…)` in the proof didn't find the program's `numbered.find (match | …)`.
The probes below show it more narrowly than the ticket says. Comparing
the two copies already works: `byComputing` and `rewrite` see them as
equal, as long as the lambda splits no number literal and doesn't call
its owner. What fails is the **`match c: e` search**, which looks for
`e` by exact term: two lifted helpers with different names never match.
The proof's copy is also still a placeholder when the search runs.
**Recommendation: option A, one helper per content.** When a lambda in a
declaration elaborates to the same helper body and type as a helper the
declaration can already see (one in the definitions it names), it *is*
that helper: the proof's term calls `solvePart2Pairwise.%match1` itself.
Nothing changes in the kernel, and nothing can become unsound, because
the kernel checks the resulting term like any other. Hashes shouldn't
move either, since a helper's hash is its content and never its name.

## 1. The problem, reproduced

Release binary at `b391cd337`, project in the lane's scratchpad
(`lane-5213/p/src/Probe/{Main,Opt,Num,Rw}.sw`). The program:

```
def firstBig (xs: List (Nat, Nat)): Option Nat :=
  xs.find (match | (a, b) => a < b) |> .map .fst
```

The proof Matt wanted to write, the same shape as `part2PairwiseSound`:

```
theorem t3 ∀ (xs: List (Nat, Nat)) (a: Nat) (found: firstBig xs = Some a):
    ∃ (b: Nat) => (a, b) ∈ xs ∧ a < b :=
  match c: xs.find (match | (a, b) => a < b) with
    | Some (x, y) =>
      let (passes, member) := List.findSome xs (match | (a, b) => a < b) (x, y) c
      rewrite <- Option.someInjective found then (y, member, passes)
```

```
[W-MATCH-NOT-FOUND] this `match` didn't find its expression in the goal …
   looked for `xs.find (arg => (match …))`
[E-NONEXHAUSTIVE] missing case: … `None`
[E-TYPE-MISMATCH] expected `Some _x = Some _y`, but this has type `firstBig xs = Some a`
```

Because the search misses `found`, `found` is never refined to `Some (x,
y) = Some a`: the `None` arm isn't dismissed and `someInjective` can't
apply. With `def isBig` named and used in both places (`t3Named`), the
same proof checks. That is the workaround day 3 used.

| # | What the proof writes | Result |
|---|---|---|
| t1 | `firstBig xs = xs.find (match \| (a, b) => a < b)` (in the old `firstBig`, without the `.map`), `byComputing` | **checks** |
| t2 | the same with `p => match p with \| (a, b) => a < b` | **checks** |
| t7, t8 | `xs.map (match \| Some x => x \| None => 0)`, clause and ordinary lambda (no record eta) | **check** |
| t11 | a lambda capturing a parameter (`… => x + limit`) | **checks** |
| t10 | `xs.map (match \| 0 => 1 \| n => n)`: a number literal pattern | **`E-REFL`**, "two different `(match …)` … print alike but are different hidden functions" |
| t12 | `rewrite h`, `h: xs.find (match \| …) = None`, goal `firstBig xs = None` | **checks** |
| t3, t6, t13 | `match c: xs.find (match \| …)`, clause or ordinary lambda | **`W-MATCH-NOT-FOUND`** |
| t4 | `match c: xs.find (p => isBig2 p)`, `isBig2` a top-level `def` with the same arms | **`W-MATCH-NOT-FOUND`** |
| t5 | `firstBig xs = xs.find isBig2 …`, `byComputing` | **checks** |

So:

- **An ordinary lambda has the same problem.** `p => match p with …` is
  exactly the clause lambda (docs/syntax.md, "Clause lambdas": "each is a
  lambda over an ordinary `match`"); both lift to `owner.%matchN`.
- **Conversion already identifies most copies** (docs/core.md, "The
  equality rule", Rule C): a stuck call of a definition that *opens by
  tree* has its residual case tree as its head, so two helpers with the
  same tree are equal whatever their names. This is Lean 4's
  `lazy_delta_reduction_step`, as core.md says. The exceptions are the
  [limits](core.md#limits): a helper that is recursive (calls its owner),
  has a `NumCase` (a number or character literal pattern: t10), or has a
  `Quot.lift` leaf. These are rigid, and two different ones are
  "different".
- **The `match c: e` search compares exact terms.** `matching::occurs` →
  `same_in` (crates/elab/src/matching.rs, "the occurrence test (§4.4): the
  same term, looking through source locations and binder names only. No
  definitions are unfolded"). The arm `(Def(x), Def(y)) => x == y` means a
  different helper never matches, even one convertible with it (t4 v.
  t5). `rewrite` instead looks for occurrences by their outer function and
  compares by conversion, which is why t12 checks.
- **The proof's own copy is a placeholder when the search runs.** While
  a body is elaborated, its `match`es are *drafts*: frozen metavariables
  that unification treats as rigid (crates/elab/src/lift.rs, module doc).
  They become `t.%matchN` only once the body is done. SW-5107 (D3802)
  added a retry that admits closed body-level `match`es early after a
  failed attempt, but the retry admits them under the theorem's own name,
  so the search still compares two different `Def`s.
- **The helpers' names can't be reached.** Messages show `(match …)` or
  `arg => (match arg with …)`, with SW-4990's note "a function that source
  can't name". `%` isn't a name character, so `firstBig.%match1` can't be
  written. `stitchwort doc` and the language server skip `….%match` names
  (driver `doc.rs`, `uses.rs` credits them to the owner). The one way to
  name a program's function from a proof today is a **local `def`** in
  the program's body (`solvePart2Pairwise.isApart`, docs/syntax.md "Local
  definitions"). The note on t10's error suggests exactly that.

## 2. How a clause lambda elaborates now

1. Parsing lowers `match | p => e` to `x => match x with | p => e`
   (`crates/syntax/src/lower/`).
2. The `match` is elaborated where it's written and recorded as a
   `Draft`: a frozen metavariable applied to the variables in scope
   (`lift::draft_with`, reached from `matching.rs`, `cases.rs`,
   `literal_facts.rs` and `lib.rs`).
3. When the owner's body is done, `Elaborator::lift` resolves the drafts
   together. It substitutes solved metavariables, works out each draft's
   captures (the variables it uses, closed under their types and the
   drafts it calls, ordered by dependency), and splits the drafts into
   strongly connected components. Each component becomes a definition
   `owner.%matchN`: the captures as leading parameters, then the `match`'s
   own, with the case tree as its body. It is admitted alone, or joins the
   owner's group if it calls the owner. The frozen metavariable is solved
   with `owner.%matchN c₁ … cₖ`.
4. To the kernel a helper is an ordinary definition (docs/core.md,
   "Definitions", "Case trees"). It has equations (`owner.%match1.eq2`,
   hidden from docs), a row in `tables.lifted` and `match_columns`, and
   it is a *candidate* that the interface digest leaves out when no root
   reaches it (`cache/mod.rs` `digest_prep`, interface-digest-cache.md
   C.1). Its hash is its type's and body's: names aren't hashed
   (docs/core.md, "Hashing").

## 3. Options

All are judged by the end state; migration cost doesn't count (D2303).

### A. One helper per content (recommended)

**The rule.** When a draft resolves to a helper whose type and body
(with locations stripped) are identical to those of a final helper the
declaration may reuse, the draft's call is that helper's call, and no
new definition is made. A declaration may reuse a helper when:

- it is a helper of a definition the declaration already refers to (in
  its signature or statement, or earlier in its body), or of a helper
  reachable through those definitions' bodies; or
- it is an earlier draft of the same batch (two identical lambdas in one
  body share a helper).

A helper owned by a theorem is never reused: it is proof-private (D3736),
and the interface digest leaves it out.

This is what Lean does with matchers. `mkMatcherAuxDefinition` is
"Similar to `mkAuxDefinition`, but uses the cache `matcherExt`": it
looks the new matcher's value up in an environment extension
(`PHashMap MatcherKey Name`), and on a hit returns the existing constant
instead of adding one (lean4 `src/Lean/Meta/Match/Match.lean`; the cache
is kept from reusing a private matcher in an exported context). Lean's
matcher differs in one way: it takes the motive, the discriminants and
the *alternatives* as arguments (`MatcherInfo.arity = numParams + 1 +
numDiscrs + numAlts`, `src/Lean/Meta/Match/MatcherInfo.lean`). So a
Lean matcher is only the split's skeleton, and is shared far more
often. In Stitchwort the arms are inside the helper, so reuse needs the
same arms. That is exactly the "same lambda written again" case.

**When the reuse happens: two places.**

1. *At lift* (stage 1): `lift`'s step 4 looks each component up before
   declaring it. This alone fixes the program side: identical lambdas
   share a helper. It also fixes the proof whenever the proof's draft
   gets resolved before the search reruns, which is SW-5107's retry: the
   first attempt fails, the retry pre-admits the closed `match`, the
   lookup returns `firstBig.%match1`, and the retry's search finds it. So
   t3 should check after stage 1, at the price of a second attempt
   (estimated; confirm with t3 as the stage's test).
2. *At the draft* (stage 2): in `draft_with`, a `match` that is closed
   where it's written (no unsolved metavariable, nothing pending, calls
   no other draft) is looked up at once. On a hit, its call is the final
   helper's from the start, with no frozen metavariable and no retry. On
   a miss it drafts as today. Unlike SW-5107's rejected option B, nothing
   new is admitted early, so helper numbering is unchanged. A hit's call
   unfolds where today a draft was rigid: that is the point of it, and
   it is also the risk (below).

**What users write.** The program's lambda, again, in the proof: `match
c: numbered.find (match | (place, claim) => …)`. No names, no `def`
pulled out. If anything about the copy differs (an arm, a capture's
type, an implicit solved another way), there is no hit and things
behave as today. The `W-MATCH-NOT-FOUND` note should then say that the
written `match` differs from the program's: the search can compare the
two helpers' bodies to find where (stage 3).

**What proofs see.** The goal still shows `(match …)`. It is now the
same helper on both sides, so `rewrite`, `match c:`, `cases`, `auto`'s
`mentions_match` and conversion all treat it as one function. That
includes the cases conversion refuses today, a `NumCase` helper (t10)
and an owner-calling one: the copy *is* the program's helper, so it is
equal "by name", Rule C's first shortcut.

**Kernel.** None. The kernel receives a term that calls an existing,
final definition. docs/core.md is unchanged.

**Soundness.** There is no new trust. The kernel checks the reused call
like any other. The only failure would be silent and in the statement:
a theorem's statement calling a helper whose content differs from what
was written. Keying on the exact type and body (stripped of locations,
compared exactly after a hash lookup, never by hash alone) rules that
out.

**Hashes and caching.** A definition's hash covers its type and body
with names and locations left out, and "references to other declarations
are hashed as their hashes" (docs/core.md, "Tests and content hashes").
So `t.%match1` and `firstBig.%match1` already hash alike, and for a
non-recursive helper the kernel's `def_hash` can serve as the lookup key
(the exact comparison follows a hit). Reuse should therefore leave every
non-recursive helper's caller's hash where it is (estimated;
`hash_stability` confirms). An owner-calling helper hashes inside its
owner's group, so a proof that now calls it changes hash. That is
migration, which doesn't count. For the cache, reuse makes a
declaration's elaboration depend on a dependency's helpers. Limiting
reuse to helpers of definitions the declaration refers to keeps that
inside what its key already covers: those definitions' bodies are in
the interface digest, and their helpers are reached from them. Helpers
of theorems, which the digest leaves out, are excluded for that reason.
The lookup table is built from `tables.lifted` rows of the loaded
namespaces, so a replayed namespace serves it too.

**Performance.** One hash and one map lookup per helper at lift, and per
closed `match` at drafting in stage 2. Fewer definitions are admitted
where lambdas repeat. Both are small next to elaborating the `match`
(estimated).

**Risk.** Stage 1 is low: it changes only which equal definition a call
names. Stage 2 is medium: a passing body that today meets a rigid draft
would meet an unfolding call, which could solve an implicit argument
differently. SW-5107's option B analysis applies, but only to closed
`match`es that hit, which are rare outside proofs restating their
program (estimated; to be measured with the quick tier and the whole-AoC
check that Overmind runs). D3813 asks whether stage 2 covers programs
too or only theorems.

### B. Compare helpers by conversion in the search, and add a content rule to conversion

Make `same_in` treat two helper `Def`s as the same when they're
convertible, or when their content hashes are equal. Then add a kernel
rule saying "two definitions with the same content hash are equal",
for the limits that Rule C leaves rigid (t10).

- **Users write** the same as A. **Proofs see** two different helpers
  that are equal, so goals can still show two `(match …)` that print
  alike, with today's note.
- **Kernel:** a new equal-only shortcut in Rule C, a change to
  docs/core.md, and a Fable review (D3473). Sound (same hash, same term,
  same unfolding), but it adds trust in the hash at the kernel's core,
  which the kernel avoids today.
- **It doesn't fix the draft problem.** The proof's copy is a frozen
  metavariable when the search runs. B needs A's retry or stage 2 anyway.
- **Performance:** the occurrence test runs on every subterm of the goal
  and the hypotheses, so a conversion check there is costly. A hash
  comparison is cheap, but needs each helper's hash at hand in the
  elaborator.

B is A with extra machinery in the kernel, and it doesn't improve the
end state.

### C. Name the program's lambda

Either make the generated names writable (`firstBig.match1`) or add a
label to a lambda (`xs.find (isBig@ match | …)`, say).

- Generated numbers move when a `match` is added above: a proof naming
  `match3` silently names another lambda, or breaks. Rejected.
- A label is new syntax that does what a local `def` does already
  (`def isApart … := match | …` in the body, used as
  `solvePart2Pairwise.isApart`). The friction is that naming at all
  works against the clause-lambda style; a shorter way to name doesn't
  remove it.
- No kernel, hash or cache impact (names aren't hashed).

Worth keeping only as the fallback for an owner-calling lambda, where A
works only if the copy calls the owner exactly as the program does. A
local `def` already covers that.

### D. Don't lift: keep `match` as a term

Give the kernel a `match` term form usable anywhere, so two copies
compare structurally.

- A kernel change at the centre (docs/core.md: "`Case` … only appears at
  the top of a definition, forming a case tree"). Unfolding policy,
  termination (size change reads case trees), erasure, the JS and `rt`
  back ends, equation lemmas and `walk` all assume case trees on
  definitions.
- Structural comparison still fails for copies that differ in an
  irrelevant way, the same as A's misses.
- Lean doesn't do this either: it lifts matchers and shares them.

Rejected: a large, hard-to-reverse kernel change for what A gets in the
elaborator.

### E. Lean-style matchers: lift the split, pass the arms

Lift only the skeleton (patterns, motive), with the arms as arguments,
and share skeletons as Lean does.

- More sharing than A: `match | (a, b) => a < b` and `match | (a, b) =>
  b < a` share a matcher, and the arms are ordinary terms in the goal,
  so the search compares them as written.
- Recursion through a matcher goes through a function argument, which
  size change can't see. Lean preprocesses matchers for structural
  recursion; Stitchwort would need the same. Every case-tree consumer
  above changes, and calls get an extra closure each.
- Goals would show the arms with the matcher (closer to Lean's `match`
  display), a different display from today's `(match …)`.

Too large for this friction. Note it as the direction to look at if
sharing beyond identical lambdas is ever wanted.

## 4. Recommendation

Option A, in stages. Stage 1 (reuse at lift) is a small, low-risk
change in `lift.rs`. With SW-5107's retry it should already let day 3
write the program's clause lambda in its proof. Stage 2 (reuse at the
draft) makes that work on the first attempt and without the retry's
extra cost. Stage 3 gives `W-MATCH-NOT-FOUND` a note for a near miss.
B, C, D and E are rejected for the reasons above.

### D questions

**D3812: adopt "one helper per content" (option A)?** [rec: yes]

- *Problem:* a proof can't refer to a clause lambda from the program.
  Writing it again makes a second hidden function, and `match c: e`
  doesn't find the program's. Day 3 had to pull `isApart` out of the
  program, against the house style.
- *Change:* a lambda that elaborates to the same body and type as a
  helper of a definition the declaration refers to becomes a call of
  that helper. No kernel change, and no name to write.
- *Effect:* t3 (day 3's proof shape) checks with the lambda left in the
  program, and so do t10's number-pattern case and owner-calling
  lambdas that are copied exactly. No hash should move for
  non-recursive helpers (estimated; `hash_stability` will say). A
  lambda that differs in any way behaves as today.

**D3813: should a lambda written in a program also get reuse while it is
elaborated (stage 2), or only in a theorem?** [rec: everywhere]

- *Problem:* stage 1 fixes proofs only through a failed first attempt
  and a retry. Reuse while elaborating avoids that, but it changes how a
  passing body elaborates: a call that unfolds where today a
  placeholder stays rigid.
- *Change:* everywhere, so programs and proofs follow one rule; or in
  theorem bodies only, which are sealed, so nothing outside them can
  change.
- *Effect:* "everywhere" is one rule to document and reason about. The
  hits in programs are rare, since a program seldom repeats a lambda
  from a function it calls (estimated), and the quick tier and
  Overmind's whole-AoC check measure them. If those show trouble,
  falling back to theorems only is a one-line condition.

## 5. Implementation plan

Agent-time estimates, from similar past lane sizes (SW-5107's option A
was about an hour on Opus).

| Stage | Work | Model | Estimate |
|---|---|---|---|
| 1 | `lift.rs`: a content key for a resolved component (type and body with locations stripped, hashed and then compared exactly), a lookup table over `tables.lifted` rows of the definitions in reach (signature first, then names met in the body), excluding theorem-owned helpers; reuse on a hit, including identical drafts in one batch. Examples: `examples/accept/clause-lambda-in-proof.sw` (t3 and t13), `…-numcase.sw` (t10). Reject example: a lambda differing in one arm still fails, with today's note. `hash_stability` snapshots re-recorded. docs/syntax.md "Clause lambdas" and "Proving things about a definition with an inner `match`" reworded; guide page on proofs about programs | Opus (lift is core elaboration, D2506) | 60–90 min |
| 2 | `draft_with`: look up a closed `match` at once, with the same key and table; no frozen metavariable on a hit. Check that t3 passes on the first attempt (a counter or a debug log of retries) | Opus | 45–60 min |
| 3 | `W-MATCH-NOT-FOUND`, `E-REFL` notes: when the looked-for expression and the goal hold helpers with the same patterns but different bodies, say which arm or capture differs | Sonnet | 30–45 min |
| 4 | Day 3 (in Matt's clone, once merged): inline `isApart` back as a clause lambda, proof unchanged but for the lambda | Sonnet | 15 min |

The verifier for stages 1 and 2 is the `hash_stability` snapshots and
the example kinds, plus a whole `tools/fmt` `check --no-cache`. Stage 2
changes an elaborator route, so that check applies (verifier note,
22 Nov). The broad check is Overmind's.
