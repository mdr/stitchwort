# Trial 20: a small spreadsheet, by a newcomer

> The program is in [SW-9338-sheet](SW-9338-sheet), the small programs behind the findings in [SW-9338-probes](SW-9338-probes).

Friday 1 January 2027, 17:03 to 18:20, on compiler `0e1606561e`. I knew the guide, `docs/syntax.md`, `--help`, `doc`, `search` and the compiler's messages until the program was done, with one lapse: at 17:48 I read a few definitions of `Text` in the library's source. I had wanted more than their signatures, which is all `doc` shows. In the second go at (e), after the program was done, I looked there twice more. Checks ran with one job, at a load of 7 to 9. Figures are measured unless a line says *judgement*.

## Verdict

Yes, I would use it for this. The program ran a quarter of an hour after I started, gave exact numbers, and told fourteen mistakes in one run, each with line and column. All five proofs are done, (a) to (d) in about ten minutes together; (e), that a printed formula reads back, took 29 minutes and three times the lines of the program.

What would make me hesitate:

1. **A wrong proof step is refused far more slowly than a right one is accepted.** The same file takes under a second when right and 7 to 31 s when its last step is wrong, more for each step before it. In the spreadsheet this was 23 s to over 165 s (finding 1).
2. **Proofs about a parser are long.** 1,650 of the 2,577 lines of proof are for (e).
3. **Three of five breaks were seen by a proof and by no test, and one by neither.** I had swapped `min` and `max`, and nothing noticed until I wrote a test for them.

## Times

| Step | Clock | Minutes | Checks |
|---|---|---|---|
| Guide and first draft (the compiler was still being built) | 17:03-17:12 | 9 | 0 |
| The program working | 17:12-17:18 | 6 | 7 |
| 20,000 cells; tests | 17:18-17:19 | 1 | 2 |
| (a), (b) | 17:19-17:26 | 7, of which 4 lost (friction) | about 14 |
| (c) | 17:26-17:27 | 1 | about 7 |
| (d) | 17:27-17:29 | 2 | about 4 |
| (e), first go: whole numbers only, no texts | 17:29-17:52 | 23 | about 30 |
| Five breaks | 17:53-17:54 | 2 | 5, and 5 test runs |
| `round` and formats: program, tests, proofs | 17:54-18:01 | 6, of which 4 waiting for two checks | about 7 |
| (e), second go: texts, then decimals | 18:05-18:11 | 6 | about 12 |
| Small programs for the findings, the board | 18:02-18:05, 18:12-18:15 | 6 | not logged |

My log has 90 runs of the compiler, `test` and `audit` included. Over 30 s:

| Seconds | What |
|---|---|
| 166 (stopped) | `Names`: a wrong `rewrite` in `cellReads`, 1,262 MB |
| 165 (stopped) | the whole project just after the change: `Print` with a formula form missing |
| 90 (stopped) | `Print`, the same |
| 60, 60, 45 (stopped) | `Print`: a wrong step in `comparisonReads`, in `callReads`, and a wrong field name in `atomReads` |
| 40, 38 | `Print`: a wrong step in `chainReads` and another |
| 52, 44 | `audit` of the project, nothing wrong |

Every check over 30 s was of something wrong. The finished project takes 16 s from nothing, with the library cached. It has no warnings and no open goals, and `audit` passes all 115 theorems. 33 lint hints are left, mostly names that hide others in `Print`.

## Size

| Part | Lines |
|---|---|
| Program (model, reader, working out, printing, commands) | 557 |
| Tests (14) | 89 |
| (a), inside the program | 9 of those 557 |
| (b) | 375 |
| (c) | 124 |
| (d) | 428 |
| (e) | 1,650 |

## Choices

- Numbers are exact fractions: `0.1 + 0.2` is `0.3`, and `1 / 3 * 3` is `1`. A literal keeps its digits and places, so `3.50` prints as it was written.
- A blank cell is 0 in arithmetic and is left out of `sum`, `min` and `max`.
- What a cell uses is read off the formula, so a branch of an `if` that isn't taken counts. That makes "is on a circle" independent of values and of the order of work.
- A cell that depends on a circle says so. A cell can be on a circle that isn't listed, if its circle runs through a cell already worked out; it still counts as circular.
- `Args` has no subcommands, so `set` and `why` are matched by hand.

## What the theorems promise, and what they don't

- **(a)** Working out always ends. Each visit takes its cell out of the cells left, and `removeSmaller` says that makes fewer. It doesn't say how long it takes.
- **(b)** `outcomesAgree`: when no circle is reported, every filled cell's outcome is its formula's value on the outcomes of the others. It doesn't say that no report means no circle, nor that the formula's value is what a user expects: `Formula.value` is the definition, and swapping `min` and `max` in it breaks nothing here.
- **(c)** `circlesAreCircles`: in each reported circle every cell uses the next and the last uses the first. It doesn't say that every circle is reported, nor that the cells marked circular are the right ones.
- **(d)** `onlyDependants`: putting a formula in a cell leaves the outcome of every other cell that doesn't depend on it, directly or not, with circles or without. It is about outcomes, not about what `set` prints. "Depends" counts untaken branches.
- **(e)** `readsBack`: printing a formula and reading it gives the same formula. Its one condition is that ranges run from top left to bottom right. The reader refuses any other range, but that isn't proved. It is about one formula, not a whole file, and not about cells' formats.

None says anything about the table, the CSV, `why`, or the text and place of a mistake. Those have tests.

(e) changed the program once: the formula's parser was one function with local helpers, and each helper had to become a function of its own to have a lemma. *Judgement*: it reads slightly better. (a) to (d) changed nothing.

## The breaks

| Break | Proofs | Tests (11 then) | The message |
|---|---|---|---|
| A cell that uses a circular cell is worked out as if it weren't | `notStuck` and two of (d) | none | A type mismatch; you have to know the proof |
| The circle listed in the wrong direction | `visitCircles` (c) | none | The same |
| The condition of an `if` left out of what a formula uses | `valueOfUses`, `valueClean` (b) | none | The same |
| `a - (b - c)` printed without its brackets | 3 of (e) | 1, "a formula reads back" | The test's name says it best |
| (extra) `min` and `max` swapped | **none** | **none** | A test for them was added afterwards |

Each check took about 17 s. I had no test of a cell behind a circle with a value of its own, nor of a circle of three: the proofs found what I hadn't thought to test.

## The change: `round(x, places)` and a cell's own number format

`B2 : 2 = A1 / 3` shows two places; the value, and the CSV, stay exact.

| Part | Lines added | Lines removed |
|---|---|---|
| Program | 72 | 17 |
| Tests (2 more) | 12 | 1 |
| Proofs of (a), (c), (d) | 0 | 0 |
| Proof of (b) | 15 | 0 |
| Proof of (e), as it stood then | 82 | 16 |

The format cost no proof anything. The program and its tests were done within about a minute. Checking the whole project then took over 165 s and was stopped: a formula form missing from `Print` was named at once, but the lemmas that it broke were tried over and over.

## 20,000 cells

With a chain of 5,000. The output is the same, byte for byte, from `run` and `run --js`.

| | Seconds | Memory |
|---|---|---|
| `csv`, native program | 0.5 to 0.7 | |
| `set A1 "= 2"`, native | 0.6 | |
| `why` at the chain's end (5,008 lines), native | 0.6 | |
| `csv`, `run` | 1.4 | 322 MB |
| `csv`, `run --js` | 2.2 | 235 MB |

The chain is followed by recursion 5,000 deep, and no stack gave way. A second sheet, whose first cell already needs the whole chain, was no slower.

## Findings

Heaviest first. I found no wrong answer and no crash.

**1. Slow: one wrong step at the end of a chain costs more for each step before it.** In [slow-rewrite-all.sw](SW-9338-probes/slow-rewrite-all.sw), 44 lines, the last step's value is wrong. The error is known after 3 s and then other ways are tried:

| Steps before it | 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| Wrong ([1](SW-9338-probes/slow-1-more.sw), [2](SW-9338-probes/slow-2-more.sw), [3 more](SW-9338-probes/slow-3-more.sw)) | 7 s | 11 s | 17 s | 31 s |
| Right ([a](SW-9338-probes/right-slow-rewrite-all.sw), [b](SW-9338-probes/right-slow-2-more.sw)) | under 1 s | | 1 s | |

Neighbours: without a `rewrite` it is as slow ([slow-no-rewrite.sw](SW-9338-probes/slow-no-rewrite.sw), 26 s). A wrong argument earlier in the chain is refused in 1 s. So is a wrong value made of plain variables ([slow-wrong-step.sw](SW-9338-probes/slow-wrong-step.sw)). *Judgement*: it is slow when two values that differ have a number's text inside them. It cost me about 12 minutes, the most of anything here. Ctrl-C does print the error, as the note says; a time limit that kills outright shows nothing.

**2. Refused though right, with a note that can't be acted on.** `rewrite List.appendNil at whole` ends in E-REWRITE-BUDGET, "couldn't decide whether a part … is the rule's left side", and its two notes print the same expression. With the list given (`List.appendNil xs`) it works at once; the advice is "a more specific equation", which I understood only afterwards. Three places in `Print.sw`; [rewrite-budget.patch](SW-9338-probes/rewrite-budget.patch) brings them back. Two attempts at a small program both checked, so I don't have one.

**3. Misleading: `byComputing` after `let (a, b) := (x, y)`.** [let-tuple.sw](SW-9338-probes/let-tuple.sw): the names no longer stand for `x` and `y`, so `pair = (a, b)` fails with "aren't equal". Nothing says that the pattern `let` is why; two plain `let`s work.

**4. Misleading: an error at a mark picks up another alternative's wish.** [ensure-neighbours.sw](SW-9338-probes/ensure-neighbours.sw): "there is no function called 'summ'; expected '(', got 's'". `Parse.oneOf [call, group]` says it and `[group, call]` doesn't; `Parse.optional call` followed by a number does too. The user of my program sees this.

**5. Misleading: `.read` says to add `.read`.** [read-neighbours.sw](SW-9338-probes/read-neighbours.sw): for `(a != b) = True`, `fact.read same` is refused, and the note says to add `.read`, which is there. `.read.read` works. The same for `(a != b) = False` from `≠`; one `.read` is enough for `(a == b) = False`.

**6. Misleading: a type named like its namespace can't get a function from a child namespace.** [names](SW-9338-probes/names): in `Board.Show`, `def Board.double` is refused since `Board` "means the namespace", and the advice, to write `double`, makes another function: `board.double` still isn't found. I put such functions in the parent namespace.

**7. `rewrite repeatedly List.appendAssoc` says "unknown name `repeatedly`".** [repeatedly.sw](SW-9338-probes/repeatedly.sw): the rules need brackets, and nothing says so.

**8. Missing in the library.**
- `Map.removeSmaller`, as `Set` has it. Searching for the inequality finds the one for sets; I proved my own before I met `Map.sizeRemove`.
- `Parse.Runs` laws for `mark` and `ensureAt`.
- A zero-padded number reads back.
- That the pieces of `Text.splitOn` don't hold the separator.
- `Map.getInsertOther` takes key, value, other key, proof, map, and `Map.getRemoveOther` takes map, key, other key, proof.

**9. Docs.** The guide has no relation defined by cases (`type Reaches …: (from to: Nat) → Prop`, [ind.sw](SW-9338-probes/ind.sw)), which (d) needs; I guessed the syntax. It doesn't lead to the `Parse.Runs` laws, which carry all of (e); `search` did.

**10. Small things.**
- An arm that is itself a `match` takes the arms after it ([inner-match.sw](SW-9338-probes/inner-match.sw)). The message is exact, and I still did it five times.
- In a tuple, `(rewrite same, proof)` reads `proof` as a rule ([rewrite-two.sw](SW-9338-probes/rewrite-two.sw)). The note explains it.
- `search` and `doc` print `(x ∈ xs)` as a theorem's parameter, and writing it is a parse error ([member-param.sw](SW-9338-probes/member-param.sw.txt)). The note says what to write.
- A tuple for `[x, ..xs].all p` is refused in an arm and accepted in a `let` with its type stated.
- A proof's own `if` doesn't decide the program's `if` ([if-after-unfold.sw](SW-9338-probes/if-after-unfold.sw)). The guide says so; the error doesn't, and I had missed it.

**Is it known?** I searched the board's titles after the program was done. 1 is the kind of SW-8074 and SW-8816 (both open) and of SW-9306 (done). 5 is a shape that SW-6896 (done) should cover. In 8, the padded number is in SW-9334 (open), and laws for `mark` are in SW-9295, merged to `main` after this compiler was built; I haven't checked whether it covers `ensureAt`. The tuple for `all` is SW-3064 (open), and the `(x ∈ xs)` parameter was in trial 19. I found nothing for 2, 3, 4, 6, 7 and 9.

## What went well

- **The language stays out of the way.** The model, the evaluator and the parser look the way I would write them on paper.
- **Holes.** All of (e) was sketched with `?` and filled in any order, with every goal shown in one run.
- **The library's laws.** `Parse.runsSepBy1`, `Nat.fromDigitsAppend`, `Nat.digitsLengthLe` and `Text.joinWithSplitOn` were there when I needed them; texts and decimals took six minutes together.
- **Most messages** name the place, what was found and expected, and often the fix. A missing case names the case.
- **The proofs of the evaluator** followed its code, and the change left (c) and (d) alone.
- **Speed of the result**: 20,000 cells in half a second.
