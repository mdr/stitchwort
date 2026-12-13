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

## Second pass: tools/fmt (SW-6843)

Scope: the allows `lane/SW-6818` adds to `tools/fmt/src` (commit `5996dda31`,
not yet merged when this was written; line numbers are the branch's). There are
47 `@[allow]` attributes, one per declaration, silencing 79 hints: named-arguments 46,
conjunction-record 22, option-map 8, membership-list 2, conditional-item 1. Same
classes as above, and no builds or tests. Claims marked "probe" were checked with a scratch
file through main's `stitchwort lint` (and `--fix=NAME --dry-run`), and
"trial" means the converting lane should confirm it with `--fix`/`check`.

None of the sites is a top theorem (`formatKeepsProgram1`,
`formatIdempotent1`, `formatAccepts1`, the comments-kept theorem) or a
MustAccept file, and no top theorem's statement mentions a definition re-typed
below (`WordJoins`, `OpenerJoins`, `DeclKept`, `declJoins` and the conclusions
listed). Every conversion proposed keeps the statement's meaning, and none
narrows what tools/fmt accepts. (SW-6818 itself touches `Accepts1.sw` and
`CommentsKeptProof.sw`, but only in proof bodies and in `wordsViews`'s body,
where it writes a convertible method section. No top statement changes.)

### Summary

| Lint | Allows (hints) | a | b | c | d |
|---|---|---|---|---|---|
| named-arguments | 16 (46) | 15 (34): Dump.sw 2 (20 `within` calls), walk helpers 13 (14) | 1 (12): ReadBackLine.sw fixture table (or d) | | |
| conjunction-record | 21 (22) | 21: 7 by recording the producer they take apart, 14 by recording their own conclusion | | | |
| option-map | 7 (8) | 1 hint: LaysKinds.sw's `Closing` arm (trial) | 7 hints: calls back into the recursion (3 tail, 2 mutual through `Expr.walk`/`traverse`); whole-body matches (4, SW-6810's rule) | fixer bug on block bodies | |
| membership-list | 2 (2) | 2 | | Rules.sw:1080 is also a fixer conflict | |
| conditional-item | 1 (1) | 1 (same term) | | | |
| **Total** | **47 (79)** | **60 hints** | **19 hints** | | **0** |

No allow reason holds as written. Four reasons were given:

- "A record would change the statement's type" is a migration cost.
- "As its equations and proofs spell them" (named-arguments) doesn't hold:
  named arguments are the same term, so no equation or proof changes.
- "The `++` is what the proofs rewrite with" (conditional-item) doesn't hold
  either: the guarded item lowers to the same term.
- "`∈` is the same value but not the same term" (membership-list) holds for
  a theorem, but neither site is in one, and no proof reads either
  definition.

The option-map sites are the exception. Their reason ("the arms are what the
equations and proofs case on") is close to right, but the general rule belongs
in the lint, not in seven allows.

### The four fixer problems SW-6818 reported

1. **`--fix=option-map` writes text that doesn't parse (Parser.sw
   `fieldPatternValue`)**. Class c, a fixer bug. It is general, not specific
   to `Parse`. A probe with a pure `Some word => let value := word + k` then
   `Some (word, value)` arm gives "the text the fix would write doesn't
   parse: not applied (a bug in the fix)". In `driver/src/fixes.rs`,
   `option_map` takes the body text of a block arm and puts it inside
   `(x => …)` on one line, so the block's layout is lost. Two further
   faults come with it. The lint classifies a block whose tail is
   `Some e` as `.flatMap`, because `option_map_kind` doesn't look through
   `let`, so the hint names the wrong method. And a hint that offers a fix
   which can never parse still fires. The fix should: see through a
   block's `let`s to its tail when choosing `.map`; write a block body as a
   lambda whose body is indented under it, re-parsing the result before
   offering it; and, failing that, leave the fix off rather than offer a
   bad one. (For `fieldPatternValue` the hint itself should go too: see
   T-O2.)
2. **membership-list's fix conflicts with method-section on one lambda
   (Rules.sw:1080, `word => earlier.contains word.text`)**. Class c, the
   fix trial. A probe shows the conflict is a refusal, not a clash: "refused
   membership-list: … it would cause L-METHOD-SECTION". The rewritten
   lambda `word => word.text ∈ earlier` is itself a method section,
   `.text ∈ earlier`, which probes clean. The trial refuses any fix that
   causes a new diagnostic. It should accept one whose only new diagnostic
   is a hint that has a fix of its own, and apply that fix in the next
   round (`--fix` already runs rounds). Then `--fix=membership-list`
   followed by `--fix=method-section` reaches the end state. Until that is
   done, the site is a hand edit (class a).
3. **method-section fires with no fix at FollowsForms.sw 620/622 (on
   main)**. Class c, a fixer gap. Those lines are `found => found |>
   .getOrElse Plus` and `found => found.head.map Item.kind`. A probe shows
   that the pipe form `x => x |> .f args` gets the hint (the pipe is read as
   a dot chain) but no "try:" fix, while `x => x.f.g args` gets one. The
   fix writer should treat `x |> .f args` like `x.f args`. SW-6818 made
   both edits by hand, so no allow remains.
4. **bool-false-prop misses `True` arms of Prop-valued definitions and
   `True` passed as an argument; about 250 knock-on errors**. Class b and
   c, and the end state is Matt's call (D-new-1 below). Probes show:
   - `True` passed as an argument in a theorem's statement *is* flagged,
     both inside a lambda (`holds (m => True) n`) and bare (`wrap True`).
   - The lint does not look at Prop-valued definitions, deliberately: its
     doc calls their `True`/`False` arms an idiom that `byComputing`
     proofs rely on.
   - `theorem t: Unit := byComputing` is `E-TYPE-MISMATCH`.

   So a statement fixed to `Void`/`Unit` no longer matches the definitions
   and proofs built on the Bool form. `h: Good (Succ n)` unfolds to
   `False = True`, not `Void`, so `theorem … (h: Good (Succ n)): Void := h`
   fails. And every `byComputing` proof of a `True` that became `Unit`
   breaks. That is the knock-on. The lint fixes a statement by itself,
   though the statement and its family only work as a whole. Two
   consistent end states:

   - (i) **One idiom, `Void`/`Unit`, everywhere.** `byComputing` proves a
     `Unit` goal, which is a small tactic change. L-BOOL-FALSE-PROP fires
     on Prop-valued definitions' arms too. Its fix moves a statement
     together with the definitions it unfolds to, and writes the proofs'
     knock-ons (`byComputing` stays valid; `Bool.falseNotTrue h` becomes
     `h`).
   - (ii) **Keep the Bool idiom in definitions.** The statement hint stays
     quiet where the `True`/`False` is checked against a Prop-valued
     definition's Bool arm, or proved by `byComputing`, so it fires only
     where the statement stands alone.

   I recommend (i), because goals then read `Void` and not `False = True`
   throughout, which is the hint's whole point. Its first step,
   `byComputing` on `Unit`, is worth doing either way.

### Proposed tickets

| Ticket | Model, estimate | What |
|---|---|---|
| **T-F1** tools/fmt class-a sweep | Sonnet, 30 min | Dump.sw: `within code a b` becomes `code in a ..< b` (`List.inRange`, two comparisons; probe clean). Delete `within`; no proof reads `escapedAbove`/`invisibleName`. The 13 walk-helper allows: `--fix=named-arguments` (same term, so no hash or proof moves; report any it refuses). DocDump.sw:173 becomes `tag ∈ reader.kinds` (a probe of the same shape is kept by `--fix`). Rules.sw:1080 becomes `.words.any (.text ∈ earlier)` by hand (probe clean). ElementsParen.sw:89 keeps its allow (SW-6850): its `++` is the left side of another `++`, so the fix is convertible, not the same term, and the proof's `rewrite … at keys` depends on the difference; `--fix` now refuses it with that reason. LaysKinds.sw:47's `Closing` arm becomes `.map` (trial; its proofs case on `writeKinds …`, and `Option.map` computes on both constructors). Then remove the allows. Check `Syntax` and `Fmt`. |
| **T-F2** tools/fmt proposition records | Sonnet, 60 min; statement by statement by the orchestrator (D2436) | Producers first. `WordJoins` (42 references), `OpenerJoins` (10), `DeclKept` (10) and `declJoins`'s conclusion (15) become records, which clears the seven consumer sites: JoinProofs.sw:993, 1400, 1692; TouchProofs.sw:1034; PlacedProofs.sw:145, 253; and FileLexProofs.sw:575 through `declJoins`/`declPiecesOk`. Then records for the 14 conclusions: FileLexProofs.sw:64, 87, 923, 986 (the four "pieces ok" ones can share a record: `plain`, `spelled`, `pairsFollow` and one last fact); OutputFileProofs.sw:583; SettleOutputProofs.sw:112; TouchProofs.sw:1291; LexLaidProofs.sw:231, 413 (shared); ReadBackHungFrameLemmas.sw:37, 59 and ReadBackRuns.sw:210 (kind facts: `notComma`, `notCloser`, …; ReadBackTree.sw:376 then reads `.notDot`); SettleBareProofs.sw:1169. |
| **T-O1** option-map quiet on recursion | Sonnet, add to SW-6839 (T5), +15 min | Widen T5 from "a tail self-call" to "a call of the enclosing definition or of its mutual recursion group". Inside a `.map`/`.flatMap` lambda that call loses tail position and its structural argument. Sites: OutputFileProofs.sw:76 `Scan.run`, ReadBackProofs.sw:196 `HangState.after` (tail); LaysKinds.sw:47's `Fill` arm (`laysSepsKinds`, mutual); Walk.sw:429 `walkOptional`, Traverse.sw:435 `traverseOptional` (mutual with `Expr.walk`/`traverse`). |
| **T-O2** option-map keeps equations | Sonnet, add to SW-6839, +15 min | SW-6810's rule ("no firing where the fix would change a definition's equations") applied to L-OPTION-MAP as it was to L-MATCH-SOME. This covers a match that is a definition's whole body: ReadBackHungFrameLemmas.sw:106 `thenAfter`, Parser.sw:2525 `fieldPatternValue` (both its Follows and Gives proofs walk it), and `walkOptional`/`traverseOptional` again. |
| **T-O3** option-map fixer on block bodies | Sonnet, 30 min | Point 1 above. Repro: a `Some x => let y := …` then `Some (x, y)` arm; the test fails now with "doesn't parse". |
| **T-M1** method-section fix for a pipe | Sonnet, 20 min | Point 3: `x => x \|> .f args` gets the fix `(.f args)`. Repro test from the probe. |
| **T-M2** fix trial accepts a new fixable hint | Sonnet, 30 min (orchestrator's call on the rule) | Point 2: a fix isn't refused when its only new diagnostic is a hint that has a fix of its own, and the next round applies that fix. Test: membership-list on `words.any (word => earlier.contains word.text)` ends at `.text ∈ earlier`. |
| **T-N1** named-arguments quiet on a fixture table | Sonnet, 25 min (orchestrator's call; else d) | The hint stays quiet on a call that is one of three or more calls of the same function as the arms of one `match` or the items of one list. A table is read by its columns, and twelve rows of five `(name := …)` each read worse. Site: ReadBackLine.sw:1900 `lexedAt`. |
| **T-B1** `byComputing` proves `Unit` | Opus (tactic, D2506), 20 min | Needed by either D-new-1 option. Repro: `theorem t: Unit := byComputing` is `E-TYPE-MISMATCH` today. |
| **T-B2** bool-false-prop family fix | Sonnet, 60 min, after D-new-1 | (i): fire on Prop-valued definitions' arms, and move a statement with the definitions it unfolds to; or (ii): quiet where the statement meets such a definition. Then sweep tools/fmt. |
| **T-C1** conjunction-record names the producer | Sonnet, 20 min | When the chain `h.right.right.left` is taken from a value whose type is a named Prop definition (`WordJoins`, `DeclKept`) or another theorem's conclusion, the note names that definition as where the record goes. The consumer can't fix it locally, which is why seven allows sit on consumers here. |

T-O1 and T-O2 fit SW-6839 (status `next`), which already holds T5 and the
equations rule's neighbours. T-O3, T-M1 and T-M2 are one fixer lane
(about 70 min). T-F1 and T-F2 can wait for SW-6818 to merge, then run as two
lanes. T-F1 is about as long as running the fixes.

### Decisions for Matt

- **D-new-1: the `Bool` idiom in propositions (bool-false-prop).** The
  problem: statements fixed to `Void`/`Unit` no longer match Prop-valued
  definitions that still use `True`/`False` arms, which left about 250
  knock-on errors in SW-6818. The change has two options. (i) Use one idiom,
  `Void`/`Unit`, everywhere: the hint also covers those definitions, and
  `byComputing` proves `Unit`. (ii) Keep the Bool arms, and have the hint
  stay quiet where a statement meets them. What it should do: with (i),
  goals read `Void`, not `False = True`, across std, aoc and tools/fmt, and
  the fix moves a whole family in one go; with (ii), fewer edits, but two
  idioms remain. [rec: (i)]

### Per-site list

`fmt/` is `tools/fmt/src/` on `lane/SW-6818`.

| Site | Lint (hints) | Class | Note |
|---|---|---|---|
| fmt/Syntax/Dump.sw:52 `escapedAbove`, :110 `invisibleName` | named-arguments (20 `within` calls; the brief counts 21) | a (T-F1) | `code in 128 ..< 160` is `List.inRange`; drop `within` |
| fmt/Syntax/ReadBackLine.sw:1900 `lexedAt` | named-arguments (12 rows) | b (T-N1), else d | fixture table |
| fmt/Fmt/DeclFactsProofs.sw:86; DeclHangProofs.sw:547, 623; Passes.sw:249; Rules.sw:637, 978, 1530, 1541, 1731; Syntax/DeclParser.sw:1254; Lexer.sw:302; Parser.sw:44; Statements.sw:317 | named-arguments (14) | a (T-F1) | same term; `ElHangs kinds doc (indent := 0) …` and `itemsAfter (before := None) (index := 0) …` say more than bare numbers |
| fmt/Fmt/JoinProofs.sw:993, 1400, 1692; TouchProofs.sw:1034 | conjunction-record | a (T-F2) | chains into `WordJoins`/`OpenerJoins`: record the producer |
| fmt/Fmt/PlacedProofs.sw:145, 253 | conjunction-record | a (T-F2) | chains into `DeclKept` (`runKept`): record the producer |
| fmt/Fmt/FileLexProofs.sw:575 | conjunction-record | a (T-F2) | chains into `declJoins` and `declPiecesOk` |
| fmt/Syntax/ReadBackTree.sw:376 | conjunction-record | a (T-F2) | chain into `wordKinds`: record it |
| fmt/Fmt/FileLexProofs.sw:64, 87, 923, 986 | conjunction-record | a (T-F2) | four-fact "pieces ok" conclusions; one shared record |
| fmt/Fmt/OutputFileProofs.sw:583; SettleOutputProofs.sw:112; TouchProofs.sw:1291; Syntax/SettleBareProofs.sw:1169 | conjunction-record | a (T-F2) | conclusions with 2 to 5 uses each |
| fmt/Syntax/LexLaidProofs.sw:231, 413 | conjunction-record | a (T-F2) | same four facts; shared record |
| fmt/Syntax/ReadBackHungFrameLemmas.sw:37, 59; ReadBackRuns.sw:210 | conjunction-record | a (T-F2) | five kind facts each; records with `not…` fields |
| fmt/Fmt/LaysKinds.sw:47 `laysKinds` | option-map (2) | a for `Closing` (T-F1, trial); b for `Fill` (T-O1) | `Fill` calls `laysSepsKinds`, in the same mutual group |
| fmt/Fmt/OutputFileProofs.sw:76 `Scan.run`; Syntax/ReadBackProofs.sw:196 `HangState.after` | option-map | b (T-O1, = SW-6839 T5) | tail self-call |
| fmt/Fmt/Walk.sw:429 `walkOptional`; Syntax/Traverse.sw:435 `traverseOptional` | option-map | b (T-O1, T-O2) | mutual structural recursion through `Expr.walk`; whole body |
| fmt/Syntax/ReadBackHungFrameLemmas.sw:106 `thenAfter` | option-map | b (T-O2) | whole body |
| fmt/Syntax/Parser.sw:2525 `fieldPatternValue` | option-map | b (T-O2) + c (T-O3) | whole body, walked by its Follows/Gives proofs; the fix doesn't parse |
| fmt/Fmt/DocDump.sw:173 `Reader.read` | membership-list | a (T-F1) | program code, no proof reads it; the fix is kept in a probe |
| fmt/Fmt/Rules.sw:1080 `propositionIn` | membership-list | a (T-F1, by hand) + c (T-M2) | `.words.any (.text ∈ earlier)` |
| fmt/Fmt/ElementsParen.sw:89 `notedLeafLowers` | conditional-item | a (T-F1) | the guarded item is the same term |

Findings beside the allows:

- The four reasons were copied onto every allow of the same lint, whatever
  the site. The named-arguments reason talks of "equations and proofs" on
  `importDoc` and `textLiteral`, which have neither. A tidy lane writes a
  reason per site, or says that it is a lint question.
- L-CONJUNCTION-RECORD flags the consumer of a conjunction but never the
  Prop definition that produces it (`WordJoins` and `DeclKept` are `def`s,
  which it doesn't check). That is why the hint landed on the wrong side
  (T-C1).
