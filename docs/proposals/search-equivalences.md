# Search equivalences: finding a lemma stated in the other form

**Status:** design note, nothing built. Ticket SW-7196, from SW-2186's
report. Decisions for Matt in [§6](#6-decisions-for-matt).

Labels: **[measured]** run for this note on 18 Dec 2026 with main's
release CLI (built 06:43, after the SW-2186 merge `8dff9e9ea6`);
**[cited]** read at the source given; **[read]** read in this repo;
**[estimated]** a judgement.

## 1. The problem

[SW-2182](../reviews/SW-2182-search-misses.md) took 32 lemmas that AoC code
once restated from std and searched for each by its statement's shape.
Plain `stitchwort search` found 10. SW-2186 taught search three
other ways of writing a statement (`==` through each type's own equality
function, an `↔` premise as two implications, an `∧` conclusion a side at
a time, an equation turned round) and refused hand-picked rules for one
form or another. That found 4 more (`natEqSelf`, `natSound`, `maxAtLeast`,
`zipNext`): **14 of 32** [measured: the first three rerun today, rank 1;
`zipNext` rank 1].

18 still miss. Eight of them are the same fact in an equivalent form that
std states differently; the other ten are something else (§3, table).
The eight are the target here. The decisive measurement: **write the
query in std's form by hand and search finds the lemma at rank 1** in
every case tried [measured]:

| Query as AoC wrote it (misses) | Same query in std's form | Found |
|---|---|---|
| `Nat.digitCount (?x: Nat) ≠ 0` | `0 < Nat.digitCount (?x: Nat)` | `Nat.digitCountPos`, #1 of 2 |
| `… → List.Any (x => f x = Some found) xs` | `… → ∃ (x ∈ xs) => f x = Some found` | `List.memOfFindMap`, #1 of 1 |
| `(?xs: List Nat).foldLeft ?start Nat.min ≤ ?start` | `… Ord.min ≤ ?start` | `List.foldMinLeStart`, #1 of 2 |
| `?y ∈ … → (?xs).filterMap ?f ≠ []` (shape) | `(?y: b) ∈ List.filterMap (?xs: List a) ?f` | `List.memFilterMapIntro`, #1 of 12 |
| `1 ≤ ?c → ?c ≤ ?b * ?c` (shape) | `(?b: Nat) ≤ ?b * (?c: Nat)` | `Nat.leMulPos`, #1 of 122 |

So matching works; what is missing is knowing the other form. The user,
or an agent, usually doesn't: that is why they restated the lemma. The
proving guide today says "Equivalent conclusions that differ in shape
… aren't matched: search for both forms" (§5) [read].

## 2. What others do

- **Lean/Mathlib: one form by convention, not by search.** Mathlib
  "fix[es] once and for all a `simp` normal form for the way something is
  to be expressed", naming `0 < n` among `n ≠ 0`, `n > 0`, `1 ≤ n`…, and
  `s.Nonempty` over `s ≠ ∅`; lemmas are stated in that form, and
  "normalizing lemmas" (`@[simp]`) move a goal into it; Batteries' `simpNF`
  linter checks simp lemmas' left sides are normal [cited:
  leanprover-community.github.io/extras/simp.html]. I did not check
  whether Mathlib's current `Nat` lemmas still prefer `0 < n` (I recall a
  later move towards `n ≠ 0`; unverified).
- **Lean's `exact?`/`apply?` do not normalise the goal.** `LibrarySearch.lean`
  passes the goal's type to the lookup as it is; it also searches the goal
  after `symm`, and indexes each `↔` lemma's two directions (`mp`/`mpr`)
  [cited: lean4 `src/Lean/Meta/Tactic/LibrarySearch.lean`, master, read
  today]. Equivalent shapes are left to the library's one-form convention.
- **Loogle** matches at reducible transparency with no rewrite set
  (`search.md` card S7) [read].
- **Rocq.** `Search` matches syntactic subterms [cited: Rocq reference
  manual, "Vernacular commands", first 100k characters only]. The old
  `SearchIsos` searched modulo type isomorphisms (argument order, currying),
  structural laws, not library-declared ones [cited: D. Delahaye,
  *Information Retrieval in a Coq Proof Library Using Type Isomorphisms*,
  TYPES'99, LNCS 1956; abstract only]. A November 2026 paper hashes
  Mathlib theorems modulo binder permutation and currying to find
  duplicates [cited: Leßmann, Henniger, Poesia, Amin, arXiv 2611.29603,
  abstract only; its rewrite set is not stated there: unverified].
- **Isabelle** `find_theorems` has `simp:` (theorems that rewrite a term),
  no search modulo user equivalences (`search.md` card S4) [read].

No system I could check searches modulo equivalences a library declares.
The common answer is Mathlib's: one form per idea plus a rewrite set to
reach it. Stitchwort's std already leans the other way: std-lemma-libraries
§4.2 says to state lemmas "in the spelling user code writes" and, "where
both forms are common", give "one bridge lemma" [read]. Those bridge
lemmas are exactly what this note would make search read.

## 3. The 18 remaining misses

| Lemma | Cause | A (declared equivalences) | B (normal form) |
|---|---|---|---|
| `digitCountNonZero` | `≠ 0` vs `0 <` | yes, with a new `Nat.nonzeroIffPos` | yes |
| `findMapAny` | `List.Any` vs `∃ (x ∈ xs)` | yes, with a new `List.anyIffExists` (std has only `anyMember`, one way) | yes |
| `foldMinLe` | `Nat.min` vs `Ord.min` | yes, tagging `Ord.minNat` (applied or not) | yes |
| `foldMinLeMember` | same | yes | yes |
| `filterMapNotNil` | `≠ []` vs a member | with `≠ [] ↔ ∃ y => y ∈ ys` **and** searching an `∃` conclusion's body (stage 3) | same two pieces |
| `containsFromList` | Bool `=` vs `↔` of `∈` | only two steps deep (`Bool` `a = b ↔ (a = True ↔ b = True)`, then `contains = True ↔ ∈` on each side) (stage 3) | yes, if each bridge is oriented |
| `digitListNonZero` | `length (digits x) ≠ 0` | two steps, and only if `Nat.digitCountLength` is tagged, a fact about one function, not a second spelling | same |
| `copiesLeProduct` | `y ≤ x * y` vs `x ≤ x * y` | only if commutativity is tagged (D-C: no) | no (can't orient `mulComm`) |
| `eqTrue`, `equalOf`, `absDiffFixed` | premise `a = b` to substitute first | no | no |
| `nearSelf` | `(… ≤ 1) = True` computes from `absDiff m m = 0` | no | no |
| `orFalse`, `andTrueLeft` | need the hypothesis (`p = False`, an `∨` case) | no | no |
| `memSort` | two lemmas composed (`sortPerm`, `memPerm`) | no | no |
| `positionExt`, `positionEta` | in AoC, not std | no | no |

So: **A finds 4 at depth one** (14 → 18 of 32), **6 with stage 3**
(two steps and `∃`), 7 if `digitCountLength` is tagged [estimated from
the hand queries above; the two-step cases were not probed]. B reaches
the same 7 without a depth limit. Doing nothing finds 0 unprompted. The
three premise-substitution misses want a different, generic rule
(a premise `a = b` also searched with `b` replaced by `a`, like SW-2186's
∧ split); that is a separate ticket, not an equivalence.

## 4. Options

### A. Std declares equivalences; search tries the other side

**The change.** An attribute on a lemma whose statement, after its
variables, is `L ↔ R` or `l = r` with no premises: `@[search.equivalent]`
(name: D-B). The elaborator refuses it anywhere else, so every tag is a
kernel-checked equivalence. Std tags its bridges: `Nat.nonzeroIffPos`
(new; std has the two halves `Nat.nonzeroPos`, `Nat.nonzeroOfPos`),
`List.anyIffExists` (new), `List.anyIff`, `List.anyReads`,
`List.memContains`, `Set.containsFromListIff`, `Ord.minNat`, a `Bool`
`a = b ↔ (a = True ↔ b = True)` (new, from `Bool.eqOfIff`), and the
nonempty one. A project can tag its own.

Search reads the tagged lemmas once per load. When the filtered pass
finds nothing (the slot SW-2186's other ways of writing use), each tagged
side that matches a subterm of the pattern (one-way, the tag's variables
filled from the pattern) is replaced by the other side, all occurrences,
giving one new pattern per tag that fits; these are searched as SW-2186's
are (`whole_only`, before the relaxed pass), at most 16. An equation
whose side is a function (`Ord.min` at `Nat`) also replaces the function
unapplied: search patterns are not proofs, so no extensionality is needed
to list a result. A hit says how: a warning naming the tag ("`d ≠ 0` read
as `0 < d`, by `Nat.nonzeroIffPos`") and `equivalence` in the JSON, so
the reader knows the bridge to apply.

**Cost.** Stage 1 (§7) about 50 min agent time. Load: reading tags is a
walk over lemmas already loaded; matching ten-odd tags against a pattern's
subterms is microseconds per query [estimated]. Queries that already find
something are untouched.

**Risks.**
- *Floods.* A tag whose side is very general (`x = y`, a bare `Bool`)
  would fit every pattern. Rule: a tagged side must have a head constant
  (as `rewrite repeatedly` refuses a left side with none); `≠` is `¬ (_ = _)`
  and has one. Running only after an empty filtered pass, and `whole_only`,
  is what kept SW-2186's alternatives clean.
- *Ranking.* Equivalence hits only appear when the direct search found
  nothing, so they never push a direct hit down.
- *Keeping tags honest.* A wrong tag can't claim anything false (the
  kernel proved it); it can only add noise. The risk is tags creeping
  onto any `↔` lemma. Two guards: the rule in std-lemma-libraries §4.2
  (tag a bridge only where both spellings are common in user code), and a
  snapshot test listing every std tag, so each addition shows in review.
- *`search --at`.* Closing proofs need the bridge applied
  (`(Nat.nonzeroIffPos _).backward (Nat.digitCountPos x)`), easy at the top
  of a conclusion or premise, harder inside a term (congruence). Stage 4,
  later, top-level only.

### B. Normalise query and library to one form per idea

**The change.** A designated oriented set (`rules` declarations exist,
D3639; search would read one by name, say `Search.normalForms`), applied
by `rewrite repeatedly`'s machinery to the pattern and to every std
lemma's statement at index time; matching then compares normal forms.

**Cost.** Larger: each of std's 5,997 theorems [measured: `grep -c`] is
rewritten when the index is built, every load or cached with it; the set
needs a direction per idea, confluence and termination checks (Mathlib
needs `simpNF` for this), and `rules` takes only equations today, so
`↔` bridges wait on `↔` rewriting (simp-revisited Q3, SW-2706). About
2–3 h agent time over three stages [estimated].

**Risks.** Results would be matched on statements nobody wrote, so a
result's displayed type and why it matched drift apart; a direction per
idea is a statement-style choice for all of std (`≠ 0` or `0 <`), which
§4.2 deliberately avoided; a non-confluent set silently loses matches.
It gains over A only the composite cases, which A's stage 3 also reaches
at depth two.

### C. Do nothing; document "search both forms"

**The change.** Already done in the proving guide (§5). Could add a short
list of common pairs (`≠ 0`/`0 <`, `≠ []`/member, `List.Any`/`∃`,
`Nat.min`/`Ord.min`, `Bool =`/`↔`).

**Cost.** Minutes. **Effect.** 0 of 8 found unprompted; an agent that
reads the list and reruns finds them at rank 1 (table in §1). The list
goes stale as std grows, and the restatements SW-2182 counted are what
happens when people don't think of the other form.

## 5. Recommendation

Option A, in stages. It turns std's bridge lemmas, which §4.2 already
asks for, into search knowledge: 4 of the 8 at once, 6–7 with a
two-step stage, no change to queries that already succeed, and every tag
kernel-checked. B costs several times more for the same misses, plus a
std-wide choice of one spelling per idea that std has chosen not to make.
C costs nothing but finds nothing by itself; keep its list in the guide
anyway, since it helps today.

## 6. Decisions for Matt

- **D-A. Adopt std-declared equivalences for search (option A), rather
  than a normal form (B) or the guide alone (C)?** *Problem:* 8 of 18
  remaining misses are the same fact in another form, and the user
  doesn't know which. *Change:* tagged `↔`/`=` lemmas; search tries the
  other side when nothing else matched. *Effect:* plain search 14 → 18 of
  32 at stage 1, about 20 with stage 3 [estimated]. **[rec: yes, A]**
- **D-B. The attribute's spelling: `@[search.equivalent]`?** It is
  user-visible and projects may use it. Alternatives: `@[search.same]`,
  `@[equivalent]` (shorter, but suggests a meaning beyond search). Dotted
  like `@[walk.done]`, saying who reads it. An alternative to an
  attribute is a named `rules`-style set in one std file (one place to
  read, as D3639 chose for rewriting); rejected here because `rules`
  takes only equations, projects couldn't add theirs, and a search tag
  changes no proof's meaning, which was D3639's reason. **[rec:
  `@[search.equivalent]`, with the snapshot listing as the one place to
  read]**
- **D-C. Leave commutativity (`Nat.mulComm`, `Nat.addComm`) out of the
  equivalences?** Tagging it would find `copiesLeProduct`, but every
  pattern with `*` or `+` would gain swapped variants (`a * b * c` has
  many), and matching modulo AC is a different mechanism. **[rec: yes,
  leave it out; reconsider with a measured list of misses]**

Orchestrator's calls, recorded here: the new std bridges' names follow the
naming guide; depth two and the `∃`-body rule are stage 3, dropped if they
flood; the premise-substitution rule is a separate ticket.

## 7. Plan

| Stage | What | Model | Estimate (agent time) |
|---|---|---|---|
| 1 | Attribute and its check (`↔` or `=`, no premises, sides with a head); search reads tags, one step, ≤ 16 alternatives after an empty filtered pass, warning and JSON `equivalence`; tests in `search_match.rs` for one `↔` and one function-level equation; snapshot test of std's tags; syntax.md and guide lines; self-hosted formatter check that it reads the attribute (attributes are existing syntax) | Opus (extends SW-2186's search code) | 50 min |
| 2 | Std: add `Nat.nonzeroIffPos`, `List.anyIffExists`, the `≠ []` and `Bool` bridges; tag them and `List.anyIff`, `List.anyReads`, `List.memContains`, `Set.containsFromListIff`, `Ord.minNat`; rerun SW-2182's 8 rows by name and update that table | Sonnet | 25 min |
| 3 | Two steps deep, and an `∃` conclusion also searched by its body with the witness a hole; measure the three cases, keep only if no flood on SW-2182's 32 | Sonnet | 25 min |
| 4 (later, if `--at` users ask) | `search --at` closers through a top-level equivalence, `.forward`/`.backward` applied, kernel-checked | Opus | 40 min |

The self-retrieval and proof-use benchmarks (`search.md` §6) belong to the
verifier or Overmind after stage 1 and 3, not to the lanes; expected
unchanged, since only empty-result queries change.

## 8. What was not verified

- Mathlib's current preferred form for `Nat` nonzero; the simp page alone
  was read.
- Rocq's `SearchPattern`/`SearchRewrite` text (past the page's first 100k
  characters); Delahaye's and Leßmann et al.'s papers beyond their
  abstracts.
- The two-step cases (`containsFromList`, `digitListNonZero`) and the
  `∃`-body rule were not probed by hand; their counts are estimates.
- Whether the unifier meets `≤` on `Nat` with `Ord.lessEq` for the fold
  lemmas without help: the hand query with `Ord.min` and `≤` found
  `List.foldMinLeStart`, so it appears to [measured], but
  `foldMinLeMember` was not probed.
