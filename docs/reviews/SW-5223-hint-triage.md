# SW-5223: triage of the three big hint groups

Paper lane, Opus, 30 Nov 2026. Question: for the three hint groups `lint
--fix` can't reach, does following the hint make the code better, as a
reader of the code would judge it? Recommend keep, narrow, or extend
`--fix` for each.

## Counts

Overmind's count at `42d96f78c`: aoc 684 + games/rogue 26 hints. The three
groups this note covers are 467 of them:

| Lint | Total | The part `--fix` can't reach |
|---|---|---|
| `L-SHADOW` | 198 | 184 inside theorem proofs (the lint has no fix: the name is the author's) |
| `L-MEMBERSHIP` | 206 | 184 in theorem statements (`--fix` never edits a statement) |
| `L-NAMED-ARGUMENTS` | 109 | 99 in tests (a hint: only `--fix=named-arguments` applies it, and nobody has run it) |

**How the sample was taken.** `stitchwort lint` (the release binary at
`602287995`) on chosen namespaces: the `Proofs`, `Tests` and `Spec`
namespaces of 22 days across 2018, 2020, 2021, 2024 and 2025, plus
`Aoc.Common.Proofs` and `Aoc.Common.Tests`; then 16 more `Tests`
namespaces and `Rogue.Tests`, picked by grepping for calls with two number
literals. That gave 75 `L-SHADOW`, 63 `L-MEMBERSHIP` and 86
`L-NAMED-ARGUMENTS` hints. Where the brief asked for about 30 a group, each
group has more than twice that, so the shape counts below are close to the
whole group's.

## 1. `L-SHADOW` in proofs

### Shapes (75 sampled: 71 in proofs, 4 in `Spec` definitions)

| Shape | Count | Does renaming help? |
|---|---|---|
| **S1. A lambda passed to a lemma, restating a program's function.** The lemma needs the function the program uses (a `filter` predicate, a `map` or `count` function, a fold's step), and the proof writes it as the program does, with the program's parameter name, which is also the name of the element the proof is about | 55 | No. The lambda is a one-line argument whose scope is its own body; its name matches the definition it restates, which is how a reader checks it is the same function. A new name (`n` for `number`) reads no better and breaks that match |
| **S2. A lambda that introduces a `∀`'s variables or an `∃`'s witness** (`Exists.elim … (same both => …)`, a `let pair: ∀ (one other: Computer) => … := one other held => …`), named as the statement names them | 10 | Mostly no: the proving guide's style is to name what you introduce after the statement's binders, and that is what shadows. 2 of the 10 would read a little better renamed (a nested `Exists.elim` reusing `both`, `same`) |
| **S3. A `let` that rebinds a hypothesis to the same thing, transformed or rebuilt** (`let fed: canFeed x y = True := rewrite canFeedTakes then fed`, `let plot: Position := { row, column }` right after `match plot with \| { row, column }`) | 2 | Arguable: this is `rewrite … at h then` written longhand, which L-SHADOW exempts. D3803 decided `let` rebindings fire, so they stay |
| **S4. A `let` or destructuring that gives an outer name to a different fact** | 4 | Yes: two facts with one name, and the inner one hides a parameter the reader saw in the statement |
| **S5. A `Spec` definition's lambda** (`Parse.SepBy … (read u => read = [',']) read values`): the separator's text named like the whole input | 4 | Yes. Not in proofs, so outside this group |

Examples:

- S1: `aoc/src/Aoc/Year2021/Day03/Proofs/Proofs.sw:20`, `rewrite List.countCons rest number (number => bitOf number == Some True)`; `aoc/src/Aoc/Year2020/Day20/Proofs/Monsters.sw:106`, `List.memMap _ column (…) (column => [row, column])`; `aoc/src/Aoc/Year2024/Day02/Proofs/Dampener.sw:29`, `anyRemovedNever rest (levels => holds [level, ..levels]) (levels => never [level, ..levels])` (the theorem's parameter is `levels`; each lambda is the program's per-removal function). Also `Common/Proofs/Life.sw:51-54` (three), `Year2024/Day23/Proofs/Links.sw:98-153` (four copies of `(pair: Connection) => [pair, pair.reverse]`), `Year2025/Day07/Proofs/Part1.sw:241-308` (four).
- S2: `aoc/src/Aoc/Year2024/Day23/Proofs/Part1.sw:89`, `let pair: ∀ (one other: Computer) => … := one other held => …` inside a callback that already bound `one other`; `aoc/src/Aoc/Common/Proofs/Elimination.sw:287`, `(pick same => rewrite forced then …)`; the two where a rename helps: `aoc/src/Aoc/Year2024/Day12/Proofs/Joined.sw:66` and `aoc/src/Aoc/Year2024/Day16/Proofs/Part1.sw:178`.
- S3: `aoc/src/Aoc/Year2020/Day10/Proofs/Facts.sw:54`, `aoc/src/Aoc/Year2024/Day12/Proofs/Sides.sw:135`.
- S4: `aoc/src/Aoc/Year2021/Day17/Proofs/Answers.sw:113`, `let below := most.right …` where the theorem's `below` is `target.top < 0`; `aoc/src/Aoc/Common/Proofs/Grid.sw:201`, `let (Both inBlock other) :=` hiding the parameter `other: Position` with a proof; `aoc/src/Aoc/Year2018/Day01/Proofs/Modular.sw:212`, `let found: … = Some meeting` hiding the found `(group, level)` pair.
- S5: `aoc/src/Aoc/Year2020/Day13/Spec/Spec.sw:31`, `aoc/src/Aoc/Year2020/Day20/Spec/Spec.sw:27`.

### Recommendation: narrow

In a theorem's proof, a **lambda parameter** stops firing. `let` names and
pattern binders (match arms, destructuring `let`s) keep firing, as do
lambdas everywhere outside proofs (programs, `Spec` definitions, tests),
which is where Matt's motivating example lives (`groupByMulti`'s inner `m`).

Why that's right: in the sample, 65 of 71 proof hints are lambdas, and in
63 of those the hint asks for a name that is worse than the one there,
because a proof's lambdas are either a program's function restated for a
lemma (S1) or the introduction of a statement's variables (S2). Both are
named by something outside the lambda, the program or the statement, and
the shadowing is a consequence of naming them well. A newcomer reading
`List.countCons rest number (number => bitOf number == Some True)` sees the
program's predicate; one reading `(n => bitOf n == Some True)` has to check
that it is. The 6 `let` and pattern hints left in proofs include all 4
where renaming really helps (S4). Projected to the group: about 170 of the
184 go, about 15 stay, and those are worth an author's look.

What it costs: the 2 S2 cases where a rename would help a little stop
being flagged. A narrower rule (only lambdas whose body is one line, or
only lambda arguments of a call) would keep those but is harder to explain
and still leaves S2's statement-named intros firing.

Sweep plan for what stays (about 15 in aoc, after the narrowing):
Sonnet, renaming by hand, one commit per year, about 20 min; the S3
rebindings may be rewritten as `rewrite … at h then` where that reads the
same, or left with `@[allow "shadow"]`.

## 2. `L-MEMBERSHIP` in statements

### Shapes (63 sampled: 52 in statements, 11 inside proofs)

| Shape | Count | Example |
|---|---|---|
| **M1. A hypothesis's type** | 22 | `aoc/src/Aoc/Year2024/Day23/Proofs/Part2.sw:63`, `(held: (one.union other).contains key = True)`; `aoc/src/Aoc/Year2024/Day16/Proofs/Part2.sw:167`, `(there: (tilesScoring fromStart toEnd best).contains tile = True)`; `aoc/src/Aoc/Year2024/Day23/Proofs/Part1.sw:23`, `(made: List.Mem party (madeSets network.links))` |
| **M2. The conclusion, a plain fact** | 14 | `aoc/src/Aoc/Year2018/Day01/Proofs/Modular.sw:93`, `(firstPlaces changes).contains (placeOf …) = True`; `aoc/src/Aoc/Year2024/Day23/Proofs/Part2.sw:81`, `one.contains key = True ∧ other.contains key = True` |
| **M3. One side of a characterisation `↔`**, the other a spec predicate or already `∈` | 8 | `aoc/src/Aoc/Year2024/Day16/Proofs/Part2.sw:204`, `(maze.bestTiles.contains tile = True) ↔ (OnBestPath maze best tile)`; `aoc/src/Aoc/Year2024/Day12/Proofs/Regions.sw:20-21`, `(…foldLeft seen Set.insert).contains position = True ↔ (seen.contains position = True) ∨ (position ∈ plots)`, which mixes both spellings in one line; `aoc/src/Aoc/Year2024/Day23/Proofs/Links.sw:34` |
| **M4. Nested in `∧`, `∨`, `∃`, or a `Bool` argument** | 8 | `aoc/src/Aoc/Common/Proofs/Life.sw:47`, `rule (alive.contains cell) …`, whose own proof's `calc` already writes `rule (cell ∈ alive)`; `aoc/src/Aoc/Year2020/Day20/Proofs/Monsters.sw:198` |
| **M5. Inside a proof** (a `let`'s annotation, an eliminator's motive, a `calc` step) | 11 | `aoc/src/Aoc/Year2018/Day01/Proofs/Modular.sw:186`, `aoc/src/Aoc/Year2024/Day23/Proofs/Part1.sw:87`, `aoc/src/Aoc/Year2024/Day23/Proofs/Part2.sw:137`. Not statements, so `--fix=membership` should have rewritten them; this is SW-5194's second finding (fixes the log never mentions), not this group |

In every M1-M4 case the `∈` form reads better: `(held: key ∈ one.union
other)`, `tile ∈ maze.bestTiles ↔ OnBestPath maze best tile`, `position ∈
plots.foldLeft seen Set.insert ↔ position ∈ seen ∨ position ∈ plots`. None
of these is a wording an author chose over `∈`: most were written before
`∈` covered sets and maps (SW-5141), and several sit next to `∈` written
the new way (Regions.sw:21, Life.sw:47 against its own `calc`, Part2.sw:35
`member ∈ clique → (…).contains member = True`). The proving guide writes
`x ∈ xs` in its own statement examples.

**What the proofs would need: nothing.** The fix is *same term*: `x ∈ s`
elaborates to exactly `s.contains x = True` (and `List.Mem x xs`), so every
statement's hash is kept, every proof still checks, and every caller sees
the same statement. The reason `--fix` gives for leaving statements alone
(docs/proposals/lint.md §3.2: "a mechanical rewrite of it changes what
callers see and, by the hash chain, every dependant's hash") holds for the
convertible and proved-equal classes, not for this one, and `--fix`'s trial
already checks a same-term fix's promise by comparing every hash. There is
a precedent: `theorem-binders` is applied inside statements because it
keeps the statement.

### Recommendation: extend `--fix` (D3814)

Change the rule "a fix inside a theorem's statement is never applied" to
"never applied unless its class is *same term*" (with `theorem-binders`'s
same-statement exception kept). The trial is unchanged and refuses the fix
if any hash moves. This also reaches `L-FORALL-ARROW` (a warning, same
term, which looks at statements, and whose fix `--fix` never applies in a
theorem's statement; see Findings) and `L-RANGE` written in a statement.

Then sweep, as SW-5174 did: `stitchwort lint --fix=membership` over aoc and
games/rogue on Overmind between rolling checks, pushed as a branch for
review, about 30 min of machine time and 10 of review. The sweep promises
what it changes: same term, every hash kept, checked by the trial.

If D3814 is no, the alternative is a one-off `stitchwort sweep membership`
(like `sweep theorem-binders`), which is the same edit under another name;
keeping the hint and leaving 184 statements as they are is the worst end
state, since the hint then fires forever on code no tool will change.

## 3. `L-NAMED-ARGUMENTS` in tests

### Shapes (86 sampled: 82 in tests, 4 in programs)

| Shape | Count | Naming helps? |
|---|---|---|
| **T1. Roles not visible from the call**: sizes, counts, bounds, a value tested against bounds | 64 | Yes |
| **T2. A conventional operation**: `Nat.xor`, `Nat.shiftRight`, a symmetric `distance`, `mix`, `Nat.partitionPoint` | 14 | No better, no worse: `Nat.xor 29 7` reads fine; `Nat.shiftRight 117440 3` is clear from the name |
| **T3. Two points' coordinates**: `adjacent 3 4 2 5` with parameters `r c r2 c2` | 4 | No: the names are no clearer than the positions |

Examples:

- T1: `aoc/src/Aoc/Year2024/Day18/Tests/Examples.sw:47`, `solvePart1 7 12 (bytes example) == Some 22` (`size`, `fallen`; nine such calls); `aoc/src/Aoc/Year2025/Day02/Tests/BruteForce.sw:26`, `List.rangeFrom 154 0` (it is `count start`, not the `start count` a reader guesses); `aoc/src/Aoc/Year2025/Day09/Tests/Examples.sw:75`, `isBetween 3 7 5 ∧ isBetween 7 3 5 ∧ …` (which one is the value?); `aoc/src/Aoc/Year2024/Day22/Tests/Examples.sw:42`, `prices 9 123` (`count buyer`); `aoc/src/Aoc/Common/Tests/Grid.sw:90`, `(boxIndex 3 4).number (at 2 1)` (`height width`).
- T2: `aoc/src/Aoc/Year2024/Day17/Tests/Examples.sw:108`, `Nat.xor 29 7 == 26 && …`; `aoc/src/Aoc/Year2021/Day07/Tests/Examples.sw:34`, `(distance 16 5, distance 1 5, distance 5 5)`.
- T3: `aoc/src/Aoc/Year2025/Day04/Tests/Spec.sw:16`.

A test is the first place a newcomer looks to learn what a function does,
and in AoC the example's parameters differ from the real input's (a 7×7
grid and 12 bytes in the example, 71 and 1024 in the input), which is
exactly what the names say. Three-quarters of the sample is T1. The
remaining T2 and T3 cases are a hint, not a warning, and naming them costs
little; I found no rule that removes T2 without also removing T1 (both are
two-`Nat` calls of a named function; "std's arithmetic" would be a list of
names, not a rule).

### Recommendation: keep as is, and sweep

House style already says it (CLAUDE.md, "Make call sites read on their
own"), so no D question. Sweep plan: `stitchwort lint
--fix=named-arguments` per `Tests` namespace (same term, so it promises
every hash is kept), then a hand pass where one test repeats the same
named literal many times (Day18's nine `solvePart1 (size := 7) …` read
better as a test-local helper `onExample fallen`, Day17's `Nat.xor` table
may stay positional with `@[allow "named-arguments"]` on the test).
DeepSeek or Sonnet, about 25 min, one commit; the orchestrator checks the
touched `Tests` namespaces.

## D questions for Matt

**D3814: let `lint --fix` rewrite statements with same-term fixes?
[rec: yes]**

- *The problem:* 184 `L-MEMBERSHIP` hints sit in theorem statements
  (`(held: (network.links.neighbours one).contains other = True)`), and
  `--fix` never edits a statement, so nothing will ever clear them. The
  `∈` form reads better in every case sampled (52 of 52), and the same
  rule keeps `--fix` from applying the warning `L-FORALL-ARROW` wherever it
  fires in a theorem's statement.
- *The change:* `--fix` may apply a fix inside a statement when the fix is
  *same term*: the written form changes, the checked statement does not,
  and the trial refuses it if any hash moves. Convertible and proved-equal
  fixes still never touch a statement.
- *What it should do:* one sweep turns about 184 statements into `x ∈ s`
  form with every hash, proof and test result unchanged (estimated from
  the sample); later statements are cleaned by `--fix` like any other code.

**D3815: stop `L-SHADOW` firing on lambda parameters inside theorem
proofs? [rec: yes]**

- *The problem:* 184 of the 198 `L-SHADOW` hints are in proofs, and in the
  sample 63 of 71 there ask for a worse name: a proof's lambdas mostly
  restate a program's function for a lemma (`List.countCons rest number
  (number => bitOf number == Some True)`) or introduce a statement's
  variables, and both take their names from the program or the statement.
- *The change:* in a theorem's proof, a lambda parameter no longer fires;
  a `let`, a match arm's or a destructuring binder still does, and lambdas
  in programs, specs and tests are unchanged (D3803 and D3805 stand).
- *What it should do:* about 170 of the 184 proof hints go (estimated from
  the sample); the ~15 left include the cases where a renamed fact really
  reads better (a `let below` hiding the statement's `below`), and get a
  short rename sweep.

## Proposals for the orchestrator

- **Named-arguments sweep in tests** (keep the lint): `--fix=named-arguments`
  per `Tests` namespace plus a hand pass for repeated tables, DeepSeek or
  Sonnet, about 25 min.
- **Membership sweep in statements**, after D3814: `--fix=membership` on
  Overmind between rolling checks, as SW-5174.
- **Shadow rename sweep** of what's left after D3815, Sonnet, about 20 min.
- **SW-5194 covers the 11 in-proof `L-MEMBERSHIP` leftovers** (M5): a `let`'s
  annotation and an eliminator's motive in a proof are not statements, so
  `--fix=membership` should fix them; add the M5 examples above to it.

## Findings

- **`L-FORALL-ARROW` is never applied by `--fix` in a theorem.** It is a
  warning with a same-term fix that looks at statements, and
  `crates/driver/src/lint_fix.rs:359` skips every statement fix but
  `theorem-binders`. D3814 fixes it; otherwise the docs should say the
  warning is editor-only there.
- **`L-MEMBERSHIP-LIST` fires on proof lambdas that restate a program's
  `Bool` predicate** (`aoc/src/Aoc/Common/Proofs/Elimination.sw:72, 115,
  280`, `(item => not (settled.contains item))`). Its fix is convertible,
  not the same term, so the proof's lambda would no longer be written as
  the program's; the program and the proof should change together or not
  at all. Worth a look when L-MEMBERSHIP-LIST is next swept.
