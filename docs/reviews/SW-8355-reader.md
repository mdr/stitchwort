# A fresh reader's report on memberships as conditions (SW-8355)

Read and run: `f6337ea057`, against its merge base `12e6805d71`, on 25 December
2026. Programs: `SW-8355-reader/`, numbered as below; `both.sh` runs a file with
both binaries. Times are one run each on a busy machine; the steps don't vary.

## Verdict

**Don't merge it as it is.** I found nothing false that is accepted, and no
program that computes something else. But the review page names one odd proof
that is refused, and there are more, some of them ordinary:

- a function whose guard asks for a list by its name loses its equations and its
  `match induct` (1). This is a bug, and I'd expect people to meet it;
- a proof by `cases` in a branch under a written range or list can go from
  milliseconds to seconds, or to a refusal (2);
- three kinds of proof about lists or about `contains` are refused (3, 4, 5).

SW-8391's function mends only the cost the page describes (6). It holds for that,
and 6 is worse than the page says without it.

By the author's checks no proof in the library had to change on this version, nor
in `tools/fmt`, `games/rogue` and `aoc` on two earlier ones. So each of these is
absent from the repo as far as those checks go. A newcomer's file is another matter.

| | what | before | now | who meets it |
|---|---|---|---|---|
| 1 | equations and `match induct` of a guard on a named list | made | not made | likely |
| 2 | `cases` under a written range or list | 2 to 600 ms | up to 18 s, or refused | likely |
| 3 | a list's proof that needs the test from the condition | passes | refused | fairly likely |
| 4 | `f.eq1 … h` with `h` about `s.contains n`, on a list | passes | refused | now and then |
| 5 | `rewrite` between `n ∈ s` and `s.contains n` | passes | refused | now and then |
| 6 | a recursive function that tests its own result, by computing | 22,000 steps | 38 million | now and then |
| 7 | a chain of `&&` whose parts ask `auto` | 0.05 s | 2.3 s | seldom |

## 1. Equations and `match induct` disappear

`1-equations-gone.sw`. Four proofs pass before and are refused now.

```
def countVowels: List Char → Nat
  | [] => 0
  | [k, ..rest] if k ∈ vowels => 1 + countVowels rest
  | [_, ..rest] => countVowels rest

theorem countVowelsLe ∀ (xs: List Char): countVowels xs ≤ xs.length := match induct (countVowels xs) with …
```

`[E-NO-INDUCT] match induct needs countVowels.induct, and countVowels has none`.
`isSmall.eq1` gives `E-NO-EQUATION`: "an arm's condition is a decided proposition
in its statement but not where the definition tests it".

- **Lost** with `k ∈ small`, where `small` is a list (tried with `Nat`, `Char` and
  `Text`) or a `NonEmptyList` defined by name, and with `k ∈ d.map f`.
- **Kept** with `∉`, with `&&` beside it, on a set, on a parameter, a record's
  field, a call `of n`, the rest of the list, `[1, 2, 3]` written out, a range,
  with `if there: k ∈ small`, with `small.contains k`, and in an `if` instead of a
  guard (`tried/eqkinds.sw`, `tried/constant-guards.sw`).

**Why** (read, not run): a constant operand is left bound in the decision
(`bind::bound_decision`), and the equation maker doesn't follow that. The gap is
older: `| xs if xs = small` has no equations before this change either.

**I'd do:** mend the equation maker, which cures both, with file 1 as the test.
Or decide a list's condition plainly in `membership::member_condition`, as `if h:`
does. The author's checks can't see this loss unless a proof uses the equations,
so afterwards compare which `.eq` and `.induct` names exist in `aoc`, before and after.

## 2. `cases` in a branch takes the new fact apart

`2-range-cases.sw`, `8-literal-list-cases.sw`. The branch now has
`k ∈ 0 ..< 24` as a fact. `cases` splits on each number; it had two comparisons.

```
theorem clampLe ∀ (k: Nat): clamp k ≤ k := if k ∈ 0 ..< 24 then cases else cases
theorem clampBelow ∀ (k: Nat): clamp k < 24 := if k ∈ 0 ..< 24 then (cases then arithmetic) else cases
```

| | before | now |
|---|---|---|
| `clampLe`, `0 ..< 9` | 4 ms | 32 ms |
| `clampLe`, `0 ..< 24` | 3 ms | 256 ms |
| `clampLe`, `0 ..< 60` | 4 ms | 5.6 s |
| `clampLe`, `0 ..< 1000` | 4 ms | 3.1 s |
| the like proof, `0 ..< 100000` | 7 ms | refused, `E-RESOURCE` |
| `clampBelow`, `0 ..< 24` | 2 ms | 17.6 s |
| `clampBelow`, `0 ..< 100` | 3 ms | not done after 6 s |
| the same as a guard, `0 ..< 60` | 3 ms | 5.6 s |
| `if letter ∈ [5 vowels] then cases else cases` | 0.2 s | 1.2 s |
| the same with 7 letters | 0.5 s | 7.1 s |
| the same with 12 letters | 0.6 s | refused, `E-CASES-BUDGET`, after 35 s |

It is old for `if h: k ∈ 0 ..< 24`, which didn't finish in 20 s before either.
`arithmetic`, `rewrite`, `byFacts` and `auto` under the same ranges are as quick as
before, up to `0 ..< 100000` (`tried/rng-1000.sw`).

**In a program too**, once: `match whole: cents / 100 with` under
`if cents ∈ 1 ..< 100000000` takes 0.3 s, was 1 ms (`9-program-long-range.sw`). It
gives up at 2 million steps and goes on, so nothing is refused. A plain `match`, or
one that doesn't mention `cents`, costs nothing.

**I'd do:** see 3; and `cases` shouldn't split an unnamed condition's membership in
a written range or list.

## 3. A proof about a list no longer knows the test

`3-list-proofs.sw`. In a proof the branch of `if n ∈ s` had the fact that the test
came out `True` (or not); it has `n ∈ s` instead. For a set the two are the same
statement. For a list they aren't, and `cases` and `byFacts` don't cross over.

```
def score (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2
theorem scoredIn ∀ (n: Nat) (s: List Nat) (h: score n s = 1): n ∈ s := if n ∈ s then byFacts else cases
```

Accepted before; now `E-CASES`, stuck on the list's tail. Refused with it: the same
on a `NonEmptyList`; `rewrite (byFacts: s.contains n = True)`; a premise
`s.contains n = True`, or `= False` under `n ∉ s`. This is the first proof one
writes about such a function. `if s.contains n then byFacts else cases` still
passes, but nothing in the message says so. `if h: n ∈ s` was refused before too.

Sets, maps and ranges lose nothing here, and gain a few.

**I'd do, for 2 and 3 together:** in a proof (`proof_if`, `check_guard_if`), check
the branches with today's fact first, and with the membership only where that
fails. Then no proof accepted today is refused or slower for its fact. Nested, it
would double the checking at each level that needs the second try, so measure that. Not tried.

## 4. The hypothesis of a guarded arm's equation changed, on lists

`4-equation-hypothesis.sw`. For `| n if n ∈ s => …`, `pick.eq1` took the test
`= True` and `pick.eq2` the test `= False`. They take `n ∈ s` and `n ∉ s` now, so
`pick.eq1 s n h` with `h: s.contains n = True` is `E-TYPE-MISMATCH`, and so is a
case of `keep.induct` with its hypothesis written out. The message is good: it says
to add `.read`. The new form is the better one, and `h: n ∈ s` works before and
after. The cases of `match induct` were as before in what I tried.

An `if` inside an arm keeps the old form, `(List.decMem n s).holds = False`. So a
guard and an `if` with one condition now give differently stated cases.

**I'd do:** ask Matt; it is a refusal, with a one-word mend.

## 5. `rewrite` tells `if n ∈ s` from `if s.contains n`

`5-rewrite-contains.sw`. On sets, lists, maps and ranges:

```
theorem setTo ∀ (n: Nat) (s: Set Nat) (h: onSet n s = 7): (if s.contains n then 1 else 2) = 7 := rewrite h
```

Refused either way round, `E-REWRITE-NOTHING`. The page tells this story for its
dropped version, with `if n ∈ s` in the statement, and says that for sets "every
proof that passed passes". This one passed. Also refused: `rewrite
Bool.ifTrueElseFalse` on `if n ∈ s then True else False`, and
`Bool.ifFalseElseTrue`. Given as the proof itself (`h`, `byComputing`,
`Bool.ifTrueElseFalse _`), all of them pass.

**I'd do:** teach `rewrite` that `Decidable.elim (Bool.decTrue t)` with branches
that ignore their fact and the plain `if t` are one form. A list needs its
condition decided by the test first. SW-8391's function doesn't cure it (run).

## 6. The doubled test, in a recursive function

`6-ladder.sw`. The page says the cost doubles for "a test inside the element of a
test", and shows 5 levels. Recursion makes the levels:

```
def ladder: Nat → List Nat
  | 0 => [0]
  | Succ k => if k ∈ (ladder k).toSet then [Succ k, k] else [k]
theorem top: (ladder 14).length ≤ 2 := byComputing
```

| depth | before | now |
|---|---|---|
| 6 | 9,472 steps | 147,232 |
| 10 | 15,744 | 2,389,792 |
| 14 | 22,016 (6 ms) | 38,270,752 (11 s) |
| 18 | 28,288 (7 ms) | not done after 100 s |

A range does it too (`if steps k ∈ 3 ..< 9 then 0 else steps k + 1`, depth 12:
51,000 steps and 15.4 million). A list was as bad before, and so were `<=` and `if h:`.
Compiled runs and `test`s are not affected (`ladder 25`, 300,000 tests in a loop:
the same time and the same output).

**SW-8391's function holds**: 23,108 steps for the set at depth 14, and 2,580 for
a range with one recursive call, close to what the plain test costs (22,016 and 1,684).
**It must come before the merge.**

What it breaks in its turn, as an ordinary definition (`tried/once.sw`, beside
`tried/onceif.sw`, the same proofs with the plain `if`):

- a `decreasing` function that calls itself in a branch is refused: "there is no
  `onceCong`". The page's list has this place; the lemma is needed too;
- `match induct` no longer splits on the `if` (`eq2IfTrue`, `eq2IfFalse` become
  one `eq2`; `tried/once-induct.sw`), until `equations.rs` knows it, which the page
  also lists. That would be another refusal, so it needs a test of its own;
- `cases`, `rewrite` with a lemma, `match n ∈ s`, `arithmetic`, `byDecision` and
  rewriting inside a branch went through it.

It does nothing for 1, 2, 3 and 7.

## 7. A chain whose parts ask `auto`

`7-chains-auto.sw`. `n + 0 ∈ s && small n < 6 && n + 1 ∈ s && small n < 7 && …`,
where `small` asks `auto` for `n ≤ 5`:

| pairs | before | now | the same with `<=`, before |
|---|---|---|---|
| 2 | 11,491 steps | 29,544 | 21,592 |
| 4 | 58,632 | 621,320 | 448,145 |
| 6 | 307,546 (46 ms) | 13,165,174 (2.3 s) | 9,190,466 |

About 4.6 times for each pair, was 2.3. Nine pairs took 0.5 s and don't finish in
50 s. The right side is checked again whenever it asks `auto`, even where `auto`
had found its proof without the fact. **I'd do:** keep the first check where every
`auto` in it finds its proof (`unprovable_since`, which `if` already uses). Mends
`<=` too. Not tried.

## The other questions

**`auto` and searches (question 2).** No search that succeeds before fails now, in
about 30 tried: `getLt` and `%` under one to eleven conditions, guards after guards, 20
nested `if`s, 30 `if`s in a loop's body, disjunctions, an implicit argument found
through the fact. Twenty nested conditions with an asker that needs them went from
484 to 15 ms. I didn't find a search that finds something else: the facts are
propositions, so the proof found can't change what runs.

**Named against unnamed (3).** 34 proofs in both forms (`tried/named.sw`,
`named-h.sw`): none works with a name and not without. Two work only without:
`cases` from a map's `m.get n = None`, and `cases` from an `Int` bound.

**The form of the `if` (4).** About 65 proofs about one function, on a set, a list, a
non-empty list, a map and a range (`tried/fn*.sw`), 20 by `match induct`, 29 by the
library's laws about `if`, seven walks by `byWalking` and six opaque functions'
(`tried/walks.sw`): only what is above is newly refused. A walk takes 2 to 3 times
the steps it did.

**Goals and errors (6).** They read well: `_: n ∈ s`, `_: n ∉ 3 ..< 9`,
`_: n ∈ s ∧ n ∉ t`, and `_: n ∈ t` where `n ∉ t` failed. One small loss: "this needs
`DecEq k`" underlined the `∈` and now underlines the whole condition.

**The lint (6).** Its fix never left a broken file: it checks the file with the
change and takes back what fails (`tried/lintfix.sw`). But it refuses two fixes
there that it made before, by 4 and 5, and its fix can bring 6 into a file: the
check of `tried/lintfix2.sw` went from 0.4 s to about 6.5 s, and the fix was kept.

**Collections and types (7).** All as before: keys that are pairs, lists, records,
`Option`s, `Fin`, `Int`, `Char`; ordering behind a type parameter; `Bag`, `BiMap`,
`NonEmptyList`; conditions that perform operations (order and number of them, by
tests that ran); a condition in a type's index; local definitions; a fixed set of
3,000 primes or a list of 20,000 as the container. A file that imports one
collection and nothing else checks. A type of one's own can't stand after `∈`,
before or after.

## Not tried

- `aoc`, but for three namespaces with such conditions, which pass on this version
  (`Year2018.Day06.Proofs`, `Year2020.Day01.Proofs`, `Year2024.Day15`);
  `games/rogue`, `tools/fmt` and the examples: not run by me.
- Proofs about `{Partial}` functions, cost bounds.
- Hashes, the language server, the browser build.
- Whether the mends above work. All are proposals from reading the code.
- `tried/` has some proofs that both binaries refuse, mostly my own mistakes; they
  say nothing about the change.
