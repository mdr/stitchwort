# Audit of `@[allow "…"]` sites, 13 Dec 2026 (SW-6838)

Scope: the 105 allows in std (`crates/elab/src/std`), `aoc/src`, `games/rogue/src`
and `tools/fmt/src` on `main` at `0bf941d91`. `examples/` is left out (lint tests).
Paper audit: no builds or tests. A few claims were checked with a probe file run
through `stitchwort lint`; where a classification depends on a trial (`lint --fix`
on the namespace, or a check after the edit), the site says "trial".

Classes, as in the brief:

- **a**: change the code after all; reads as well or better and no proof gets worse.
- **b**: lint bug; the hint shouldn't fire here (rule stated generally).
- **c**: needs a std lemma, tactic or better fix first.
- **d**: genuine; the reason stands.
- **covered**: SW-6829/SW-6833 (one lane, running) already removes the allow, or
  SW-6837 (the fold sites).

Migration cost (moved hashes, re-pinned natives, snapshot churn) is not counted
against any rewrite, as the brief says. Several allow reasons give only that
cost ("moves the pinned hash", "a record would change the statement's type"),
so they're class a.

## Summary

| Lint | Count | a | b | c | d | covered |
|---|---|---|---|---|---|---|
| fold | 27 | | | | | 27 (SW-6837; views below) |
| set-operator | 14 | | | | | 14 (SW-6833) |
| range | 9 | | | | | 9 (SW-6833); 4 of them could be a, see T8 |
| conjunction-record | 9 | 9 | | | | |
| method-section | 4 | 4 | | | | |
| option-map | 4 | 2 | 1 | | 1 | |
| vec-brackets | 4 | 4 (one also b) | | | | |
| membership-list | 4 | 3 | 1 | | | |
| to-set | 3 | | 3 | | | |
| sum-by | 3 | 2 | 1 | | | |
| redundant-brackets | 3 | | | | | 3 (SW-6829) |
| proof-chain | 3 | | | | 3 | |
| literal-zero-divisor | 3 | | 3 | | | |
| insert-new | 3 | | 1 | 2 | | |
| compose | 3 | | 3 | | | |
| to-set-to-list | 2 | 2 | | | | |
| match-some | 2 | 1 | 1 | | | |
| or-fail | 1 | | 1 | | | |
| matches | 1 | | 1 | | | |
| guard-repeat | 1 | 1 | | | | |
| get-or | 1 | | 1 | | | |
| arbitrary-fuel | 1 | | | | 1 | |
| **Total** | **105** | **28** | **17** | **2** | **5** | **53** |

Vec.sw:152 is counted under a, though its recursive call needs T1 (b) as well.
Of the 52 sites not already covered, only 5 have a reason that holds. The
commonest wrong reason is a migration cost (pinned hash, statement type). The
next is a hint that should never fire on the declaration that defines its own
replacement (T1).

## Proposed tickets

Lint changes (crates/elab `lint.rs`, its docs in `docs/codes/`). Each needs a
failing lint test first, and removes the allows it makes unused (L-ALLOW-UNUSED
will flag them otherwise). T1 to T7 are small and could share one lane.

**T1. Hints quiet where their replacement is circular or not yet defined.**
[Sonnet, about 40 min] A hint that suggests a library name `R` (`∘`, `.orFail`,
`.toSet`, `.toMap`, `.getOr`, `insertNew`, `∈`, `[..u, ..v]`, a fold) does not
fire when `R`'s definition is the declaration being linted or depends on it
(the rewrite would be circular), or when `R` isn't defined yet at this point in
the library's load order. This is general, and it can't silence a right hint,
because the rewrite it would suggest doesn't elaborate or refers to itself.
SW-6833 adds a special case of the second half for L-SET-OPERATOR; T1 replaces
that case with the general rule. Sites: Function.sw:15, Effect.sw:83 (compose);
Fail.sw:27 (or-fail); Map.sw:53, Set.sw:78 (to-set); Map.sw:69 (get-or);
Set.sw:30 (insert-new); Toolkit.sw:783 (membership-list); the recursive call in
Vec.sw:152 (vec-brackets). It would also cover the fold sites List.foldLeft and
the core `Data.sw`/`Helpers.sw` ones (fold not yet defined), so tell SW-6837.

**T2. L-LITERAL-ZERO-DIVISOR quiet in theorems, Prop-valued definitions and proof
terms.** [Sonnet, 20 min] The rule already leaves `test` alone because it may pin
the total-division rule on purpose. A theorem does that too, and nothing in it
computes the wrong value the warning is about. Sites: Arith.sw:330, 366, 387.

**T3. L-TO-SET quiet in a theorem's statement.** [Sonnet, 15 min] Its fix is
convertible, not the same term, and `--fix` never applies such a fix in a
statement anyway. L-SUM-BY, L-GET-OR and L-MEMBERSHIP-LIST already stay quiet in
theorems for this reason. Site: Set/Spec.sw:583.

**T4. L-COMPOSE quiet where the lambda builds a type.** [Sonnet, 20 min] This is
a lambda whose body is a type, such as `x => ProofBox (p x)`. `Function.compose`
is between values of types in `Type`, and a type former used bare is `E-STD`
(needs its argument). This sits beside the rule's existing proof and dependent
exclusions. Site: Quot.sw:27.

**T5. L-OPTION-MAP quiet when the `Some` arm is a tail call of the enclosing
definition.** [Sonnet, 20 min] `.flatMap` moves the call under a lambda, which
breaks `@[tailrec]` and stack safety. Site: Vec.sw:117.

**T6. L-MATCHES quiet on a definition's whole body, as L-MATCH-SOME already
is.** [Sonnet, 20 min] Lifting the match changes the definition's generated
equations, which are part of its API. A probe confirms it fires there now:
`def f (input: List Char): Bool := match input with | ['.', next, .._] =>
next.isAsciiDigit | _ => False`. Site: tools/fmt Lexer.sw:246.

**T7. L-MATCH-SOME inside a definition that performs abilities: settle by
trial.** [Sonnet, 30 min] Run `lint --fix=match-some --dry-run` on
`Syntax.Lexer`. The allow says `x |> match some` isn't convertible there, which
contradicts the doc. If the trial refuses the fix, the hint should not fire
where its fix can't apply (or its fix should write `(match some | …) x`). If
the fix applies, the site becomes class a. Site: tools/fmt Lexer.sw:381.

**T8. L-RANGE: `List.rangeFrom (b - a) a` is `a ..< b`.** [Sonnet, 40 min,
after SW-6833 merges] `List.range a b` is defined as `List.rangeFrom (b - a)
a`, so this form is convertible with the range by unfolding `List.range`. That
is a real fix, unlike the `start ..< start + count` quote that SW-6833 drops.
Then a sweep, each reading clearly better ("the numbers from lo up to hi"):
Sort.sw:12 `Nat.span` → `x ..< y`; Split.sw:341 `Nat.isRun` → `lo ..< hi`, with
the `List.isRunNoEdge` calc lines restated to match; Split.sw:257 `List.runAt` →
`lo ..< Nat.firstFrom sep (Succ (n - lo)) lo`, with `List.closeRunSum`'s
statement restated to match; aoc Day 2 2025 Repeated.sw:39 `repeatedSpec` →
`Nat.pow 10 (k - 1) ..< Nat.pow 10 k` (`specWindow` may need `List.range`
unfolded first). Trial each. Should it fire in theorems? I'd say no, as now for
range hints. The sites with a plain count variable (Divides.sw:113,
Repeated.sw:80, Sight.sw:41) stay as they are: no range is the same term
there.

**T9. L-SUM-BY quiet in a definition that only theorems, Prop-valued definitions
and tests use.** [Sonnet, 30 min] The hint's case is efficiency, which doesn't
arise in a spec function nothing runs. L-ARBITRARY-FUEL already has this "called
from a theorem or a test only" test. Site: aoc Day 7 2021 Spec.sw:34. The
alternative is class a (`crabs.sumBy …`, with its proofs restated via
`List.sumMap`). Since that changes a spec, it's the AoC session's call.

**T10. `Set.insertNew` in one pass, or L-INSERT-NEW reworded.** [Sonnet, 45 min]
The lint doc says `insertNew` "does one lookup instead of two". But
`Set.insertNew` is `if set.contains key then None else Some (set.insert key)`:
the same two lookups, and it has no native. Either give it a one-pass body (a
`Map.Raw` insert that reports whether the key was there; re-prove
`Set.insertNewNone`/`Some`, so the fix's justification is unchanged), or reword
the hint as style only. If it is made one pass, rewrite `List.uniqueLoop`
(Distinct.sw:15) and `List.isDistinctFrom` (Distinct.sw:274) with it: one
lookup per element in `List.unique`, used across aoc. Their proofs case on
`Set.contains seen x`; `insertNewNone`/`insertNewSome` restate those cases.
Choosing between the two is the orchestrator's call; I'd make it one pass.

**T11. std sweep of class a sites.** [Sonnet, 60 min] Re-record hash_stability
and the core native pins. All are convertible or the same term unless noted.
- method-section: Decidable.sw:282 `complete = .impossible`; Equality.sw:138 and
  164 `backward = .right`/`.left`; Float.sw:84 `Eq.cong .bits e`. (The reasons
  are only hash moves; L-METHOD-SECTION's doc says the section is convertible.)
- option-map: Float.sw:902, `… |> .map (Float.withSign negative)` (re-pin
  `Float.toInt`); Memo.sw:78, `answer inner |> .flatMap resume` (trial:
  `answeringFold` cases on `answer (key x)` and finishes `byComputing`, and
  `Option.flatMap` computes on both constructors).
- vec-brackets: Vec.sw:152 patterns `[]`, `[x, ..xs]` and `[x, ..Vec.append xs
  v]` (same term; the inner call stays named, T1); Vec.sw:158 `[..v, x]`
  (`Vec.append` is defined by then, so the reason is stale); Vec.sw:368, 383
  statements in brackets (same term, so `rewrite` users are unaffected).
- membership-list: Toolkit.sw:791 `holds = xs.all (x => x ∈ ys)`, with the
  `List.allReads` lambdas changed to match; Toolkit.sw:818 `x ∉ xs` (not
  circular: `List.decMem` doesn't use `noRepeats`); Args.sw:290 `info.long ∈
  found.flags` (no theorem or pin reads `Args.record`; the reason has nothing
  behind it).
- sum-by: Text.sw:869 `text.toList.sumBy (c => (Char.utf8 c).length)`. The only
  proof that unfolds it is tools/fmt `LexProofs.utf8Sum`, which becomes
  `chars.foldLeft acc (n c => n + (Char.utf8 c).length) = acc + utf8Chars
  chars`, by the same induction with one `map` fewer. `utf8Length` runs on
  whole files, so this also drops an intermediate list.
- guard-repeat: Doc/Told.sw:105, an arm `| Said word s f, Said word s2 f2 =>
  Some (…)`, with the unequal case falling to `_, _ => None`. Trial
  tools/fmt `ToldDeclProofs.mergeEntryRefines` (it rewrites with `DecEq.refl
  text`) and `Doc.Proofs.mergeReadsLeft`/`Right`.

**T12. std proposition records.** [Sonnet, 40 min] Give each theorem's
conclusion a proposition record with named facts. This re-types the statements
without weakening them, so the orchestrator checks them statement by statement
(D2436). `BiMap.insertNewFromSome` and `BiMap.insertNewSome` share one record
(`keyFree`, `valueFree`, `forward`, `backward`; 11 uses); `Nat.partitionPointBounds`
gets one (`atLeastLow`, `atMostHigh`, `holdsBefore`, `failsAt`; 8 uses). Users
then read `.keyFree` instead of `.right.left`.

**T13. aoc class a sites, for the AoC session (it owns aoc work and statement
reviews).** [Sonnet, 45 min]
- conjunction-record, deep destructuring: replace `.right.right.right` chains with
  a named pattern `let (Both offWalls (Both noneRight (…))) := separate`. No
  statement changes. Sites: Day 2 2025 Templates.sw:57 (`kept`), Day 15 2024
  Part2.sw:318 and 428 (`WideSeparate`, a Spec definition, left as it is), Day
  16 2021 Decode.sw:14 (`sound.right.left.left`).
- conjunction-record, four-fact conclusions: proposition records for Day 9 2024
  FreeSpace.sw:125 `leftmostFitSome` (1 use) and Common Propagation.sw:325
  `Network.propagateTrace` (11 uses).
- sum-by: Day 18 2020 Day18.sw:60 `homework.expressions.sumBy .value`, with
  `sumSpec` given one more rule (`<- List.sumMap …`). It's program code, so the
  intermediate list goes.
- to-set-to-list: Day 23 2024 Tests/Examples.sw:80 `computers network |>
  .unique`. The spec's triples go into a `Set`, so their order never mattered;
  the reason's "relies on sorting" doesn't hold. Day 6 2026 Tests/Solving.sw:11
  `.unique` too: it is deterministic, but the solver's variable order changes,
  so the AoC session should time the test.
- match-some: Day 17 2024 Spec.sw:14, `operand |> match some | 4 => registers.a
  | 5 => registers.b | 6 => registers.c`. It is still the puzzle's table,
  without the `Some`s. It's a spec, so it's the AoC session's call; trial
  `Step.sw:11` and `Unique.sw:22`.

**Fold sites (SW-6837, not planned twice).** My view per site is in the list
below. In short: the core primitives defined before any fold and
`List.foldLeft` itself are T1's. The pinned-native Text sites are stale (class
a). The "cons case doesn't reduce" reasons hold for `sumBy`, which is a
`foldLeft`, but `List.sumByCons` exists (used in `Int/Sums.sw`, `Map.sw`), so
step lemmas can rewrite with it rather than compute (class a with that lemma).
The four tools/fmt "last one" sites suggest an L-FOLD improvement: a left fold
whose step drops its accumulator is `xs.last.getOrElse init`, and the hint
should say that, not `foldLeft`.

## Per-site list

`std/` is `crates/elab/src/std/`; `fmt/` is `tools/fmt/src/`.

| Site | Lint | Class | Reason |
|---|---|---|---|
| std/core/Decidable.sw:282 | method-section | a (T11) | `complete = .impossible`; convertible (doc), reason is only the pinned hash |
| std/core/Equality.sw:138 | method-section | a (T11) | `backward = .right`; reason is only the pinned hash |
| std/core/Equality.sw:164 | method-section | a (T11) | `backward = .left`; as above |
| std/Float/Float.sw:84 | method-section | a (T11) | `Eq.cong .bits e`; re-pin `Float.decEq` |
| std/core/Effect.sw:83 | compose | b (T1) | `∘` not yet defined in load order |
| std/core/Function.sw:15 | compose | b (T1) | definition of `∘` itself |
| std/Quot/Quot.sw:27 | compose | b (T4) | the lambda builds a type; `ProofBox ∘ p` doesn't elaborate |
| std/Fail/Fail.sw:27 | or-fail | b (T1) | `.orFail` unfolds to this definition |
| std/Nat/Arith.sw:330 | literal-zero-divisor | b (T2) | theorem stating division by zero |
| std/Nat/Arith.sw:366 | literal-zero-divisor | b (T2) | theorem stating remainder by zero |
| std/Nat/Arith.sw:387 | literal-zero-divisor | b (T2) | as above |
| std/Function/Memo.sw:78 | option-map | a (T11, trial) | `.flatMap resume`; `resume` is a value; proofs compute through `flatMap` |
| std/Float/Float.sw:902 | option-map | a (T11) | `.map (Float.withSign negative)`; reason is only the pinned native |
| std/Vec/Vec.sw:117 | option-map | b (T5) | tail self-call under `@[tailrec]` |
| aoc/…/Year2021/Day18/Day18.sw:51 | option-map | d | the `right` match mirrors the `left` one, which isn't a map; proofs case on both alike |
| std/Map/Map.sw:53 | to-set | b (T1) | definition of `.toMap` itself |
| std/Set/Set.sw:78 | to-set | b (T1) | definition of `.toSet` itself |
| std/Set/Spec.sw:583 | to-set | b (T3) | theorem statement; convertible-only fix |
| std/Map/Map.sw:69 | get-or | b (T1) | definition of `.getOr` itself (the allow has no reason comment) |
| std/Vec/Vec.sw:152 | vec-brackets | a + b (T11, T1) | patterns and cons in brackets (same term); the recursive `Vec.append` stays (circular) |
| std/Vec/Vec.sw:158 | vec-brackets | a (T11) | `[..v, x]`: `Vec.append` is defined by then; same term |
| std/Vec/Vec.sw:368 | vec-brackets | a (T11) | same term; rewrites unaffected |
| std/Vec/Vec.sw:383 | vec-brackets | a (T11) | same term; rewrites unaffected |
| std/List/Toolkit.sw:783 | membership-list | b (T1) | `List.decMem` is the decider `∈` goes through |
| std/List/Toolkit.sw:791 | membership-list | a (T11, trial) | `x ∈ ys` reduces to `ys.contains x`; lambdas in `allReads` follow |
| std/List/Toolkit.sw:818 | membership-list | a (T11) | `x ∉ xs` isn't circular; `decMem` doesn't use `noRepeats` |
| std/Args/Args.sw:290 | membership-list | a (T11) | no proof or pin reads `Args.record` |
| std/BiMap/BiMap.sw:158 | conjunction-record | a (T12) | four facts; record shared with :450 |
| std/BiMap/BiMap.sw:450 | conjunction-record | a (T12) | as above |
| std/Nat/PartitionPoint.sw:44 | conjunction-record | a (T12) | four facts; reason is only the type change |
| aoc/…/Year2025/Day02/Proofs/Templates.sw:57 | conjunction-record | a (T13) | named pattern `let` for `kept` |
| aoc/…/Year2024/Day09/Proofs/FreeSpace.sw:125 | conjunction-record | a (T13) | record; one user |
| aoc/…/Year2024/Day15/Proofs/Part2.sw:318 | conjunction-record | a (T13) | named pattern `let` for `separate`/`start` |
| aoc/…/Year2024/Day15/Proofs/Part2.sw:428 | conjunction-record | a (T13) | named pattern `let`; `WideSeparate` unchanged |
| aoc/…/Year2021/Day16/Proofs/Decode.sw:14 | conjunction-record | a (T13) | named pattern `let` for `sound` |
| aoc/…/Common/Proofs/Propagation.sw:325 | conjunction-record | a (T13) | record; 11 uses |
| std/Doc/Told.sw:105 | guard-repeat | a (T11, trial) | repeated `word` in the arm; same cases; trial fmt `mergeEntryRefines` |
| std/Text/Text.sw:869 | sum-by | a (T11) | `sumBy`; fmt `utf8Sum` restated, no harder |
| aoc/…/Year2021/Day07/Spec/Spec.sw:34 | sum-by | b (T9) | spec function nothing runs (or a, AoC session's call) |
| aoc/…/Year2020/Day18/Day18.sw:60 | sum-by | a (T13) | program code; `sumSpec` gets one `List.sumMap` rule |
| std/Set/Spec.sw:954, 958, 976, 1093, 1097, 1124, 1140 | set-operator | covered | SW-6833: no instance in scope yet |
| std/Set/Operators.sw:33, 43, 49, 54, 65, 71, 78 | set-operator | covered | SW-6833: the instance's own laws |
| std/Set/Set.sw:30 | insert-new | b (T1) | definition of `insertNew` itself |
| std/List/Distinct.sw:15 | insert-new | c (T10) | worth it once `insertNew` is one pass; today it's the same two lookups |
| std/List/Distinct.sw:274 | insert-new | c (T10) | as above |
| std/Rat/Rat.sw:430 | proof-chain | d | middle step is a page-wide fraction; `let`s name it once |
| std/Rat/Rat.sw:460 | proof-chain | d | as above |
| std/Rat/Rat.sw:617 | proof-chain | d | as above |
| std/Float/Model.sw:16 | arbitrary-fuel | d | `pow2FromPow` proves every fuel gives the answer |
| aoc/…/Year2024/Day23/Tests/Examples.sw:80 | to-set-to-list | a (T13) | `.unique`; the triples go into a set, so order is irrelevant |
| aoc/…/Year2026/Day06/Tests/Solving.sw:11 | to-set-to-list | a (T13, trial) | `.unique` is deterministic too; time the solver test |
| aoc/…/Year2024/Day17/Spec/Spec.sw:14 | match-some | a (T13, AoC session) | `match some` keeps the table, without the `Some`s |
| fmt/Syntax/Lexer.sw:381 | match-some | b (T7, trial) | fix may not be convertible in a performing body; the hint and fix must agree |
| fmt/Syntax/Lexer.sw:246 | matches | b (T6) | definition's whole body; equations are API |
| aoc/…/Common/Proofs/Grid.sw:278 | redundant-brackets | covered | SW-6829: `(at)` after a rewrite rule |
| aoc/…/Common/Proofs/Grid.sw:302 | redundant-brackets | covered | SW-6829 |
| aoc/…/Common/Proofs/GridAround.sw:44 | redundant-brackets | covered | SW-6829 |
| std/Nat/Divides.sw:113 | range | covered | SW-6833 drops the count-form hint; `rangeFrom n 1` stays (d after that) |
| std/List/Sort.sw:12 | range | covered, then a (T8) | `x ..< y` is convertible |
| std/List/Split.sw:257 | range | covered, then a (T8) | `lo ..< firstFrom …` is convertible |
| std/List/Split.sw:341 | range | covered, then a (T8) | `lo ..< hi` is convertible |
| std/List/Toolkit.sw:289 | range | covered | definition of `rangeFrom` |
| std/List/Toolkit.sw:299 | range | covered | definition of `range` |
| aoc/…/Year2025/Day02/Proofs/Repeated.sw:39 | range | covered, then a (T8) | `Nat.pow 10 (k - 1) ..< Nat.pow 10 k` |
| aoc/…/Year2025/Day02/Proofs/Repeated.sw:80 | range | covered | plain count variable; stays |
| aoc/…/Year2020/Day11/Proofs/Sight.sw:41 | range | covered | plain count variable; stays |

### Fold sites (SW-6837): views only

| Site | View |
|---|---|
| std/core/Show.sw:100 `Show.itemsAfter` | a: `foldRight` computes on a cons since SW-6449 |
| std/core/Data.sw:80 `List.lengthOnto` | d / T1: core loop before any fold |
| std/core/Data.sw:88 `List.length` | d / T1: before any fold, and itself the hint's `.length` target |
| std/core/Data.sw:95 `List.append` | d / T1: before any fold |
| std/core/Data.sw:110 `List.reverseOnto` | d / T1: before `foldLeft`, which `foldRight` is built on |
| std/core/Helpers.sw:8 `List.concatMap` | d / T1: before any fold |
| std/List/Toolkit.sw:66 `List.foldLeft` | b (T1): the fold itself |
| std/List/Toolkit.sw:622 `List.occurrences` | a likely: `foldRight` now computes; or `sumBy` with `List.sumByCons` |
| std/List/Sort.sw:69 `List.buildRuns` | d unless a `foldLeft` `.time` lemma exists |
| std/NonEmptyList/NonEmptyList.sw:163 `reverseOnto` | d unless a `foldLeft` `.time` lemma exists |
| std/Doc/Words.sw:335 `stackWords` | a with `foldRight` (computes now); the `flatMap` bracketing caveat stands |
| std/Doc/Proofs.sw:42 `stackCost` | a: `sumBy` plus `List.sumByCons` in the step lemmas |
| std/Doc/Proofs.sw:526 `stackWeight` | a: as above |
| std/Text/Basics.sw:28 `Text.foldChars` | a: reason is only the pinned native |
| std/Text/Basics.sw:162 `Text.splitChars` | a: as above |
| std/Text/Basics.sw:174 `Text.textsOf` | a: `map`; as above |
| std/Text/Basics.sw:180 `Text.charListsOf` | a: `map`; as above |
| games/rogue/…/Proofs/Rules.sw:30 `threat` | a: `sumBy` plus `List.sumByCons` for `actAllDamage`'s split |
| fmt/Fmt/AppHangProofs.sw:553 `lastArg` | L-FOLD should name `.last.getOrElse`; d as written |
| fmt/Fmt/GlueProofs.sw:71 `lastToken` | as above |
| fmt/Fmt/BracketHangProofs.sw:250 `lastTrails` | as above |
| fmt/Fmt/SourcePlainProofs.sw:81 `shapesLast` | as above |
| fmt/Fmt/Rules.sw:115 `laterCloserNotes` | d: `flatMap` bracketing |
| fmt/Fmt/Rules.sw:122 `notesAbove` | d: `flatMap` bracketing |
| fmt/Fmt/PrintHangProofs.sw:43 `leavesHang` | d: proofs induct on the newest leaf |
| fmt/Syntax/LexProofs.sw:346 `utf8Chars` | d: right-nested sum the ASCII-run lemma inducts on |
| fmt/Syntax/SettleProofs.sw:425 `leavesTexts` | d: computed a leaf at a time |

## Findings beside the allows

- `Map.sw:69` (`Map.getOr`) has an allow with no reason comment.
- L-INSERT-NEW's doc claims a lookup is saved that `Set.insertNew` doesn't save (T10).
- The allows at Equality.sw:138/164 and Lexer.sw:381 say "another term, not
  convertible", where the lint docs say convertible. One of the two is wrong. T7
  settles Lexer.sw:381; the method-section ones are convertible by the doc.

## Appendix: allows on `lane/SW-6818`

`git diff main...lane/SW-6818` (three commits, up to `83e7f1ff4`) adds no
`@[allow]` lines. The only `allow "fold"` in the diff is unchanged context
(SettleProofs.sw `leavesTexts`, listed above).
