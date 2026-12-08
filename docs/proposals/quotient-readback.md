# Map and set terms that read back enormous (SW-6325)

**Status:** design note, 8 December 2026, for the orchestrator's calls and one
decision of Matt's (D4025, [§8](#8-decision-for-matt)). A paper lane: nothing
in the repo was built or changed. The measurements are probes run with the
main checkout's release binary (built 8 Dec 22:09) in a scratch folder,
against the real standard library and against a scratch copy of it with two
definitions edited. Labels: **[measured]** (a probe here), **[checked]** (I
read the code or doc, at `fb55e673e`), **[cited]** (a ticket, the performance
log or an outside source, linked), **[inferred]** (my reasoning, not run).

It follows SW-6314's finding (performance log, "SW-6314") and builds on
[map-equality.md](map-equality.md) §7.2 (the unfolding policy for
`Quot.lift`), [full-proof-irrelevance.md](full-proof-irrelevance.md) (rules
I and F) and [bounded-readback.md](bounded-readback.md).

## 1. In short

**The problem.** A hypothesis such as `removeNewly store variable newly
removed all = Some next` reads back unfolded to 301,681 nodes, and the
elaborator reads it 12 times in `removeNewlyShape`'s six-line proof. `removeNewlyCounted`'s
natural proof costs 93.8M steps and 6.7 s.

**The cause is narrower than "quotient proofs unfold".** The checker
already keeps a definition folded when its body *is* a `Quot.lift` whose
quotient is stuck: `m.size` and `m.get k` read back as themselves. It
doesn't when the lift sits *inside a record constructor*, and every
operation that returns a map is written that way:

```
def Map.insert … (m: Map k v) (key: k) (value: v): Map k v := {
  raw = Quot.lift (rawMap => Quot.mk (Map.Raw.insert key value rawMap)) (a b same => …) m.raw
}
```

So `m.insert k v` computes to a constructor holding the lift with both its
lambdas open, and the value `v` appears in it 13 times (once as data, 12
times inside proofs). `a ∪ b` is 3,015 nodes, 96% of them the two ends of a
`Quot.sound` inside the respect proof. Nesting multiplies: an insert of a
union is 39,494 nodes.

**The change.** Write each map-returning operation as a record around a
helper whose body is the lift (`{ raw = Map.insertQuot key value m.raw }`).
The existing policy then keeps the helper's call folded. Standard library
only: no Rust, no kernel, nothing accepted changes.

**What it does [measured]**, with only `Map.insert` and `Map.liftBinary`
(union, difference, intersect) rewritten in a scratch copy of std, and the
AoC proofs untouched:

| Theorem (`Aoc.Common.Proofs`) | today: steps, time, largest read-back | with the two helpers |
|---|---|---|
| `removeNewlyCounted`, the plain proof from before SW-6311 | 93.78M, 6.7 s, 301,681 | **2.84M, 0.17 s, 649** |
| `removeNewlyShape` | 15.98M, 1.07 s, 301,681 | 0.19M, 0.012 s, 245 |
| `removeNewlyAdmits` | 10.39M, 0.69 s, 301,763 | 0.73M, 0.051 s, 710 |
| `removeNewlyShrunkCounted` (SW-6311's split) | 18.36M, 1.17 s, 222,839 | 1.10M, 0.084 s, 649 |
| `removeNewlyCases` | 1.32M, 0.071 s, 301,658 | 0.055M, 0.004 s, 222 |

That meets SW-6314's acceptance ("the plain proofs, each about 1 s") and
makes SW-6324's three elaborator changes unnecessary for this proof.
`Instruction.equationHolds` (SW-6315) is **not** helped: `Rat` is a record
with proof fields, not a quotient (§6).

**Recommendation.** Do the std rewrite now (one Sonnet lane), add a lint so
the shape isn't written again, and don't change the kernel or read-back.
Reading proofs back folded (the ticket's suggestion) is sound and
elaborator-only, but after the rewrite nothing measured here needs it; it
stays an option with a pilot gate (§4.1).

## 2. Where the nodes come from

All **[measured]** with `STITCHWORT_BIG_READBACK`, over generic keys
(`[auto ord: Ord d]`, so the dictionary is a variable, as in the AoC
proofs). "Nodes" is the unfolded read-back of the left side.

| Term | Nodes | What is in it |
|---|---|---|
| `m.size`, `m.get k`, `s.isEmpty` | under 30 | the call: the lift is the body's leaf, so it stays folded |
| `Map.Raw.insert k 1 r` | 65 | a record: `tree` (about 10 nodes) and three proof fields, each repeating `k` and the value |
| `m.insert k 1` | 246 | the lift's function (one `Map.Raw.insert` record), and its respect proof: `Quot.sound` with both ends written out (two more records) around `insertRespects` |
| `Map.Raw.union a b` | 1,449 | `unionWith`'s three branches, each over `insertWith` records |
| `a ∪ b` (sets) | 3,015 | 2 × 1,449 are `Quot.sound`'s ends, inside the respect proof; the data is under 120 |
| `a.difference b` | 5,070 | the same shape |
| `(a ∪ b) ∪ c` | 6,050 | left argument once |
| `a ∪ (b ∪ c)` | 9,060 | right argument twice (`Quot.ind`'s motive and the lift) |
| `a.difference (b ∪ c)` | 11,090 | right argument twice |
| `m.insert k (a ∪ b)` | 39,494 | the value **13 times**: (39,494 − 246) / 3,015 |
| `removeNewly … = Some next` | 301,681 | an insert of `if … then Within (all.difference gone) else Excluding gone`, `gone` a union: about 17K, 13 times, plus the tests |

The 13 copies of an inserted value are: 4 in the lift's function (`tree`
and the three proof fields of `Map.Raw.insert`'s record), 8 in
`Quot.sound`'s two ends (the same record twice), 1 in `insertRespects`.
One of the 13 is data. **[inferred]** from the printed term and the counts
above; the multiple itself is measured.

So two things multiply. Proof positions hold most of the nodes (96% of a
union, 12 of an insert's 13 copies). And they are only visible because the
lift is open at all, which is the constructor around it.

A stand-in for `removeNewly` (same body, own `Store` type) reproduces the
real numbers exactly: 301,679 nodes, 15.3M steps, 1.11 s. The same proof
over operations written with helpers: largest read-back 243 nodes, 125,788
steps, 8.6 ms. **[measured]**

## 3. What the checker does today

**[checked]**

- `Def::lift_leaf` (`crates/core/src/check.rs:2911`) is set when a
  definition's case tree has a `Quot.lift` **leaf**
  (`value::has_lift_leaf`: it walks `case` and `NumCase` branches only).
  The machine treats such a leaf as a case on its quotient: stuck, the call
  stays folded (`value.rs:2207`, `folds_on_lift`), and conversion unfolds
  it when it compares it with anything but the same call
  (docs/core.md, "limits"; map-equality.md §7.2: the policy "changes what's
  shown and when things are computed, never what's equal").
- `{ raw = Quot.lift … }` is a constructor at the leaf, so `lift_leaf` is
  false, the call computes to the constructor, and its field is the stuck
  lift as a plain value (`Head::Quot(Lift)` with its arguments).
- Unfolded read-back (`value::quote`, `Readback::Unfolded`) writes every
  argument of that lift: the function, and the respect proof under its
  three binders. Inside, proof *definitions* stay calls (rule F: a theorem
  never unfolds while checking), but their **data arguments** and
  `Quot.sound`'s implicit ends are forced and written unfolded.
- Conversion never needed any of it: rule I answers "equal" for two values
  marked proofs "and nothing inside either is looked at" (docs/core.md,
  "Proof irrelevance"). Only read-back, and what reads its result
  (`captures`, `parts`, `compile_top`, `substitute_in`, omega's atoms,
  `interfaces::refresh`), pays.
- Ten definitions in `std/Map/Map.sw` have the shape: `insertWith`,
  `insert`, `remove`, `alter`, `adjust`, `map`, `filter`, `liftBinary`
  (so `union`, `unionWith`, `intersect`, `difference` and `Set`'s, `Bag`'s
  and `Bimap`'s operations over them), `mapWithKey`, `mapMaybe`.
  `Map.liftBinaryRaw` is already a helper with a lift leaf.
  `std/Stream/Stream.sw` has two lifts to look at.

## 4. Options

### 4.1 (a) Read proof positions back as written

In `Readback::Unfolded`, a value `value::is_proof` marks a proof is read
back as `Readback::AsWritten` reads it: calls stay calls, nothing under it
is forced.

- **Sound, and the kernel is untouched [checked, inferred].** Read-back
  already has both modes, and the two terms are convertible (the comment on
  `quote_folded` says so; rule I makes any two proofs of one statement
  equal anyway). The kernel evaluates unglued, where there are no calls to
  keep, so its own read-back is the same function with the same result.
  What the elaborator builds from the smaller terms (motives, generalised
  hypotheses) is checked by the kernel as before. Term hashes of proofs
  change; that doesn't count (D2303).
- **What it would fix [inferred, not run].** An insert's value: 13 copies
  to 1 unfolded and 12 as written. A union: 3,015 to roughly 120.
  `removeNewly`'s hypothesis: 301,681 to under 5,000. It also helps every
  record with proof fields, not only quotients.
- **Cost and risk.** One branch in `visit`; `is_proof` forces nothing. The
  risk is in the readers that compare read-backs as text. A `match`
  generalises a hypothesis by finding its scrutinee's normal form in the
  hypothesis's; an occurrence inside a proof, left as written, may no
  longer be found, and the motive then doesn't type-check. So it needs the
  old read-back as a fallback when the kernel refuses, per reader, in the
  style of `quote_unfolded_keeping`'s hook (SW-4637), not a global switch.
- **Why not now.** After §4.3 the largest read-back in these proofs is 710
  nodes: there is nothing left for it to remove here. Proof tools have
  over-predicted before; this one should be piloted on a profile that
  shows proof positions dominating *after* the std rewrite (candidates in
  §6), and built only if the pilot holds.

### 4.2 (b) Keep a stuck lift folded when it is under a constructor

Two ways to make the existing policy reach `{ raw = Quot.lift … }`.

- **In the kernel's evaluator:** `has_lift_leaf` also accepts a
  constructor of a one-constructor type with a `Quot.lift` field, and the
  machine treats that leaf as it treats a bare lift. About 30 lines in
  `value.rs` and `reference.rs`, and a paragraph in docs/core.md ("limits",
  "Opens by tree"). It accepts nothing new: folding only delays unfolding.
  But it is trusted code in the area where a folded call meets record eta,
  projections (`(f x).raw`, `Frame::CallField`) and a `case` on the call,
  each of which must unfold it again. Every such path exists for a bare
  lift; each would need its test for the wrapped one (map-equality.md's A8,
  and the eight properties of its §14.2).
- **In the elaborator:** hoist a non-leaf `Quot.lift` in a definition's
  body into a generated definition, as body matches are lifted
  ([body-match-lifting.md](body-match-lifting.md)). No kernel change, but
  generated names appear in `uses`, `axioms` and computed goals, and the
  `@[time]` derivation must see through them (§4.3's cost, for every user).

Either gives users' own quotient types the fix without their knowing the
rule. Neither gives std anything §4.3 doesn't.

### 4.3 (c) Write the operations around a helper whose body is the lift

```
def Map.insertQuot [auto ord: Ord k] (key: k) (value: v) (q: Quot (Map.Raw k v) Map.Raw.Equiv):
    Quot (Map.Raw k v) Map.Raw.Equiv :=
  Quot.lift (rawMap => …) (a b same => Quot.sound (Map.Raw.insertRespects key value a b same)) q

def Map.insert [auto ord: Ord k] (m: Map k v) (key: k) (value: v): Map k v := {
  raw = Map.insertQuot key value m.raw
}
```

This is the ticket's option (c) taken one step further: not the respect
proof as a named lemma, but the whole lift as a named definition, so that
neither lambda is read.

- **What it fixes [measured].** §1's table, with two of the ten
  definitions done. `m.insert k (a ∪ b)`: 39,494 nodes to under 30.
  `a.difference (b ∪ c)`: 11,068 to 38. A failed `byComputing` now says
  `computing the left side gives { raw = Map.insertQuot k 1 m.raw }`
  where it printed the lift.
- **Nothing else moved [measured].** `check --std` of the edited
  `Map/Map.sw` and `Set/Set.sw`, theorem bodies included, passes with no
  proof changed, apart from the two time theorems below.
  `(Map.ofRaw r).insert k 1 = Map.ofRaw (Map.Raw.insert k 1 r)` and
  `m.insert k 1 = m.insertWith k 1 (new old => new)` are still
  `byComputing`: on a `Quot.mk` the helper computes, and two stuck helpers
  are compared by unfolding, as the policy promises.
- **Soundness.** Std source only. The kernel, the elaborator and what they
  accept are unchanged. Hashes of the ten definitions and what uses them
  change (D2303).
- **Cost [measured].** Declared times read the operation's body for its
  lift: with the helper, `@[time "Map.insert"]` is refused
  (`E-TIME-BOUND`: "it calls `Map.insertQuot`, whose time isn't made").
  Two declarations are affected, `Map.insert` and `Map.insertWith`
  (`toList`, `get` and `size` are leaf lifts already), and through them
  `Set/Time.sw`. The lane either declares the helpers' times
  (`@[time "Map.insertQuot"]`, over `q = Quot.mk r`) or teaches the
  derivation to read a lift through a helper that is nothing but the lift.
  The first is std-only and preferred; the second is a small elaborator
  change if the first can't state its bound. In my probe I deleted the two
  theorems, so this part is **not** measured.
- **Limit.** It is a convention. The next map-returning operation, or a
  user's own quotient record, can be written the old way and be slow
  again. Hence the lint (§5, stage 2).

### 4.4 (d) Sharing or hash-consing in read-back

The 13 copies of a value are one value read 13 times, so a memo keyed on
the value's identity would build a shared term in one pass. But `Term` is
a tree to everything that reads it: `subterms`, substitution, the kernel's
checker and the hash all walk it as 301,681 nodes unless each is given a
memo too. A cross-cutting change for a constant factor that §4.3 removes at
the source. Not recommended. **[inferred]**

### 4.5 Compared

| | Fixes `removeNewlyCounted` (plain) | `equationHolds` | Kernel | Cost |
|---|---|---|---|---|
| (a) proofs as written | est. 60× fewer nodes; steps not measured | est. 2-3× fewer nodes in its read-backs (§6) | unchanged | one branch, plus a fallback per reader; hashes |
| (b) kernel policy | as (c) [inferred] | none | **changed** (evaluator policy, docs/core.md) | about 30 lines of trusted code and its tests |
| (b) elaborator hoist | as (c) [inferred] | none | unchanged | generated definitions; time derivation |
| **(c) std helpers** | **93.8M to 2.84M steps, 6.7 s to 0.17 s [measured]** | none | unchanged | ten definitions; two time declarations; a lint |
| (d) sharing | read-back only; readers still walk the tree | the same | unchanged | every reader needs a memo |

## 5. Recommendation and end state

**End state.** Every operation that returns a quotient-backed value is a
record around a lift-leaf helper; a lint keeps it so; a stuck map
operation reads back, compares and prints as its call. Natural proofs about
stores of maps and sets check in milliseconds, and SW-6311's workarounds
(`removeNewlyPick`, `removeNewlyPicks`, `removeNewlyCases`,
`removeNewlyShrunkCounted`) go.

Stages, each a lane (§7):

1. **Std helpers** for the ten `Map` definitions and a look at `Stream`'s
   two lifts; the two time declarations restated; std hashes and pins
   re-recorded. Then the AoC proofs go back to the plain form, kept as the
   regression test SW-6314 asked for.
2. **A lint** for a `Quot.lift` under a constructor in a definition's
   body, with the fix in its note ("give the lift its own definition").
   Std has none after stage 1, so it can be an error there.
3. **A fresh profile** of the day 7 and solver proofs after stage 1, to
   say whether (a) has anything left to win. Only then a pilot of (a).

Calls I made, as the orchestrator's unless Matt objects: (c) over (a) as
the first step, because it is measured, removes the cause and touches
nothing trusted; (d) dropped; (a) gated on a pilot. SW-6324's three
elaborator items (sharing omega atoms across calls, keeping hypotheses'
read-backs between matches, `rewrite nowLeft`'s read-backs) lose their
motivating case and should be re-measured after stage 1 before anyone
builds them.

## 6. What this doesn't fix: `Rat` and `equationHolds`

`Rat` is `{ num, den, denPos, reduced }`, and `a + b` computes to that
record with nothing stuck, so there is no call to keep folded.
**[measured]** `a + b` is 79 nodes, `a + b * c` 389, with one more product
2,583, with two more 14,053: about 5.5× per term. By the printed term,
51% and then 39% of it is the data fields; the rest is the two proof
fields, which repeat the numerator, the denominator and the whole inner
record. The data grows too (`num / gcd num den` and `den / gcd num den`
each repeat both).

So (a) would take perhaps a half to two thirds of those nodes
**[inferred]**, a constant factor on the 11.7M read-back steps SW-6315's
log entry reports, not the 3× that entry still wants. The lever there is
comparing `Rat` calls by their arguments before unfolding (SW-6337), or
keeping `Rat`'s operations opaque with lemmas. This is the best candidate
for stage 3's pilot of (a).

## 7. Lanes to file

| Lane | Model | Estimate | Notes |
|---|---|---|---|
| Std: map-returning operations around lift-leaf helpers; time declarations; hashes | Sonnet | 60 min | stop and report if a helper's time can't be declared in std alone |
| AoC: `removeNewly*` back to the plain proofs, workaround definitions removed, statements unchanged; performance-log entry | Sonnet | 30 min | after the first; closes SW-6314's acceptance, supersedes most of SW-6324 |
| Lint: `Quot.lift` under a constructor | DeepSeek | 40 min | docs/syntax.md "Lints", a code page; D4025 |
| Profile after stage 1: day 7 `equationHolds` and the solver proofs, proof-position share of the large read-backs; pilot of (a) on one reader if over half | Opus | 45 min | paper plus probes; the gate for (a) |

## 8. Decision for Matt

- **D4025: leave the kernel's unfolding policy as it is, and fix this in
  the standard library with a lint to keep it fixed? [rec: yes.]**
  *The problem:* a map operation's term is huge because the checker keeps
  a stuck `Quot.lift` folded only when it is a definition's whole body,
  and `Map`'s operations wrap theirs in a record. *The change:* rewrite
  the ten operations around helpers (no trusted code), and warn when
  anyone writes the wrapped shape; the alternative is about 30 lines in
  the kernel's evaluator so that the wrapped shape folds by itself, for
  std and for users' own quotient types alike. *What it should do:* the
  std route alone takes `removeNewlyCounted`'s natural proof from 6.7 s to
  0.17 s (measured); the kernel route would give the same (estimated) and
  spare users the lint, at the price of a change, in the part of the
  kernel where a folded call meets record eta and projections, that
  nothing measured needs.

## 9. How other provers handle it

- **Lean 4.** The kernel tests proof irrelevance before reducing: in
  `is_def_eq_core`, `is_def_eq_proof_irrel` (two terms whose type is a
  proposition are equal once their types are) runs after the quick check
  and before `whnf_core` and `lazy_delta_reduction`
  ([type_checker.cpp](https://github.com/leanprover/lean4/blob/master/src/kernel/type_checker.cpp)).
  `Quot.lift f resp (Quot.mk r x)` "is definitionally equal to `f x`", and
  `Quot.sound` is an axiom
  ([reference, Quotients](https://lean-lang.org/doc/reference/latest/The-Type-System/Quotients/)).
  That is Stitchwort's rule I and lift rule. The difference that matters
  here: Lean never leaves a large proof inline in a definition.
  `abstractNestedProofs` ("Replace proofs nested in `e` with new lemmas",
  [AbstractNestedProofs.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Meta/AbstractNestedProofs.lean))
  runs on every non-recursive definition by default (`addNonRecAux`,
  `abstractProofs := true`,
  [PreDefinition/Basic.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Elab/PreDefinition/Basic.lean)).
  Option (c) is the by-hand form of what Lean automates; the elaborator
  hoist of §4.2 would be the automatic one.
- **Rocq.** `SProp` makes "all elements" of a strict proposition
  convertible, and each binder "caches information called the relevance
  mark", "used to efficiently implement proof irrelevance": Stitchwort's
  proof marks. The manual warns that code outside the kernel "may generate
  incorrect marks resulting in bugs", and that bytecode and native
  conversion don't understand irrelevance
  ([SProp](https://rocq-prover.org/doc/master/refman/addendum/sprop.html)).
  Stitchwort's kernel derives its own marks and never trusts the
  elaborator's (docs/core.md, "Proof marks"), which is why (a) would be
  safe to do outside the kernel.
- **Agda.** In `Prop`, "all elements of a type … are considered to be
  (definitionally) equal"
  ([Prop](https://agda.readthedocs.io/en/latest/language/prop.html)); for
  irrelevant arguments and fields (`.`), "the type-checker ignores
  irrelevant arguments when checking equality", and they are "never
  evaluated or compared", with "data structures with embedded proofs, like
  sorted lists" as the stated use
  ([Irrelevance](https://agda.readthedocs.io/en/latest/language/irrelevance.html)).
  That is option (a)'s premise: a proof position need not be normalised.

None of the pages read documents a rule like `lift_leaf`. Lean's and
Rocq's kernels compare two calls of one definition by their arguments and
unfold only if that fails (docs/core.md, rule C, which cites Lean's
`lazy_delta_reduction_step` and Rocq's `conversion.ml`); how their
elaborators avoid writing out a stuck lift wasn't looked up.

## 10. What this note did not do

- It didn't restate the time theorems for the helpers; the probe deleted
  `Map.insertTimeBound` and `Map.insertTimeAtMost` (§4.3).
- It checked the edited `Map/Map.sw` and `Set/Set.sw` only, not `Bag`,
  `Bimap`, `Map/ByPosition.sw`, `Set/Time.sw` or anything in `aoc/` beyond
  the theorems in §1.
- It rewrote two of the ten definitions. `remove`, `filter`, `map` and the
  rest are expected to behave the same; not run.
- (a)'s and (b)'s effects are estimates; neither was prototyped (no
  builds in a paper lane).
- The outside sources were read on 8 Dec 2026 at their `master` or
  `latest`; no versions were pinned.
