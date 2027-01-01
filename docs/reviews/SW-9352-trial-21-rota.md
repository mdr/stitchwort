# Trial 21: who works which shift, by a newcomer

> The program is in [SW-9352-rota](SW-9352-rota), the small programs behind the findings in [SW-9352-probes](SW-9352-probes).

Friday 1 January 2027, 20:32 to 21:25, on compiler `4fab21de07`. I knew the guide, `docs/syntax.md`, `--help`, `doc`, `search` and the compiler's messages until the program was done, and looked at nothing else. I noted no time when I needed more. Checks ran with one job, at a load of 6 to 18. Figures are measured unless a line says *judgement*.

## Verdict

Yes, I would use it for this, and the ability is the best part: one description of the problem gives the first rota, a count and the fairest, and the search that does it is one handler. The program worked ten minutes after I started. All five proofs are done, in 22 minutes together, and start from the text of the files.

What would make me hesitate:

1. **An error can be reported at a correct line.** After `match h: f x with` and `rewrite h at fact then`, a type error further down is reported as "`rewrite` found no `f x`" (finding 1).
2. **The obvious law of my own handler doesn't hold by computing**, both sides print the same, and nothing names the lemma that proves it (finding 2).
3. **`cases` with a lot in scope is slow**, both when it fails (18 to 73 s) and once when it succeeds (22 s, against a quarter of a second by hand).

## Times

| Step | Clock | Minutes |
|---|---|---|
| Guide and first draft (the compiler was still being built) | 20:32-20:36 | 4 |
| The program working | 20:36-20:42 | 6, much of it the first `search` building its cache |
| Tests, JavaScript, the big files | 20:42-20:44 | 2 |
| What the objections mean; adding a duty keeps the rules | 20:44-20:50 | 6 |
| The search goes through the list of all answers | 20:50-20:54 | 4 |
| (b), then (e) | 20:54-20:57 | 3 |
| (d) | 20:57-20:59 | 2 |
| (c) | 20:59-21:00 | 1 |
| (b), (c), (d) from the text of the files | 21:00-21:06 | 6 |
| Five breaks | 21:06-21:08 | 2 |
| Days off: program, proofs, tests | 21:08-21:11 | 3 |
| Timing, small programs, the board | 21:11-21:24 | 13 |

Up to 21:21 I had given 90 `check` commands, 28 `search`, 25 `doc`, 11 `run` and 7 `test`, counting a loop as one. Checks over 30 s:

| Seconds | What |
|---|---|
| 73 | `cases` for one fact in a proof with many others in scope; it failed |
| 61 | the whole project just after the change, with four errors |
| 49 | `checkExact`: one wrong step in the middle |
| 45 | one wrong `let` in a proof of 90 lines, `cases` again |
| 38 | `cases` for "the person has the skill" from "no objections"; it failed |
| 30 | the whole project with nothing wrong, 29 of them in `linesGrow` (finding 3) |

The finished project takes 14 s from nothing with the library cached, 317 MB, no warnings and no holes. `audit` takes 54 s: 73 theorems, none failed, two with a warning that its random inputs never met the conditions. The tests meet both: `none.txt` has no rota, and `small.rota` is read. 32 lint hints are left.

## Size

| Part | Lines |
|---|---|
| Program (model, search, plan, reader, check, printing, commands) | 615 |
| Tests (15) | 86 |
| What the rules mean (`Spec.sw`) | 39 |
| Proofs | 1,383 |

No proof changed the program.

## The search as an ability

```
ability Choose (option why: Type) where
  pick: List option → {Choose option why} option
  giveUp: why → {Choose option why} Empty
```

The plan reads like a plan: if nobody is willing, `giveUp` and say why; otherwise `pick` one and go on. `search` is the only handler. Its `pick` clause is a `foldLeft` over the options that calls `resume` for each. `first`, `upTo` and `best` differ only in what they do with an answer, a few lines each.

- **Natural?** Yes. In Haskell I would have used the list monad or `LogicT`, and threaded "how many dead ends so far" through a transformer. In Python I would have written a generator, and stopping early would be as easy, but not the count of dead ends or the furthest one. Here the plan knows nothing of either.
- **Less natural:** the handler's state is passed by having each clause return a function. The guide shows it, but it's the one part I had to think about. And one `Choose` has one type of option, so a plan that picks people and then days would need a sum type.
- **For proofs** it was good and bad. `Effect.Always` is no use for `pick`: it asks for every possible answer, not one of the options. So I wrote a second handler, `answers`, which lists them all, and proved that every search goes through a front part of that list (`searchTrace`). After that (b), (d) and (e) are facts about a list. That is 188 lines, which any program with such an ability would write again.

## What the theorems promise, and what they don't

- **(a)** The search always ends. This is by types: nothing is `Partial`, so there is no theorem. It doesn't say how long it takes.
- **(b)** `makeFile`: for a problem read from a file, a rota that `make` answers with keeps every rule (`Keeps` in [Spec.sw](SW-9352-rota/src/Rota/Spec.sw)) and fills every shift exactly. It is about the answer, not the printed table, and not about whether the reader understood the file. Rules are within one week: Sunday's shift and the next Monday's aren't compared.
- **(c)** `checkFile`: for a rota read from a file, `check` finds nothing exactly when the rota keeps every rule. It doesn't say that what `check` does find is described rightly.
- **(d)** `noneFile`: when `make` answers that there is no rota, there is none. When it gives up after 20,000 dead ends it says so, and that promises nothing. The shift and reasons shown are those of the dead end that came furthest; that they are *the* cause isn't claimed or proved.
- **(e)** `makeFairest`: the rota is one of the first `of` that the plan comes to, and none of those costs less. `of` is at most 1,000, so "the fairest of 1000" may not be the fairest there is. That `of` is printed.

## The breaks

| Break | Proofs | Tests (13 then) |
|---|---|---|
| One shift too many is allowed (`>` for `>=`) | `free` | **none** |
| Rest counted in minutes, not hours | `restedIff` | 3 |
| The handler skips the first option | `searchPick` | 8 |
| The search never says that it gave up | none, rightly: every claim is still true | 1 |
| (extra) The table by person shows the wrong days | **none** | **none**; a test was added afterwards |

## The change: a person may ask for a day off

`; wishes Mon` on a person's line. Those who asked are offered the shift last, each wish not kept adds one to the score, and the output names it.

| Part | Lines added | Lines removed |
|---|---|---|
| Program | 34 | 6 |
| Tests (1 more) | 8 | 0 |
| What the rules mean | 0 | 0 |
| Proofs | 8 | 9 |

Three minutes. The proofs needed the new sort key and the new score put in; one broke for a reason of its own (finding 4).

## Running it

Same output from the native program and `run --js`, byte for byte, for `make` and `count` on all seven files.

| File | `make`, native | `make`, JavaScript | `count`, native |
|---|---|---|---|
| 30 people, 60 shifts | 0.6 s | 1.1 s | 0.3 s |
| The same, with a shift that needs 16 porters | 2.1 s | 3.0 s | 2.0 s |
| The same, at most 3 shifts each: gives up after 20,000 dead ends | 37 s | 45 s | 47 s |

JavaScript includes about 0.6 s of starting. The last row is my search, not the language: it goes back to the latest choice, never to the one that caused the trouble. My first order of shifts, fewest candidates first, gave up on the second file too; fewest people *to spare* settles it.

## Findings

Heaviest first. I found no wrong answer and no crash.

**1. Misleading: a mistake inside is reported at a correct `rewrite … at` outside.** [masked-small.sw](SW-9352-probes/masked-small.sw), 12 lines: the last line is a number where a proof is wanted. The error is "`rewrite` found no `both x` in the type of `is`", two lines up, with the advice to use `is` as it is. With `?` in the last line that `rewrite` checks. Neighbours: any type error below does it, however deep ([masked-error.sw](SW-9352-probes/masked-error.sw); mended in [masked-right.sw](SW-9352-probes/masked-right.sw)). An unknown name is reported properly ([masked-unknown-name.sw](SW-9352-probes/masked-unknown-name.sw)), and so is a type error when there is no `match h:` before it ([masked-plain-at.sw](SW-9352-probes/masked-plain-at.sw)) or the `rewrite` is of the goal ([masked-in-goal.sw](SW-9352-probes/masked-in-goal.sw)). *Judgement*: the worst here, since it sends you to mend what is right. It cost about a minute and a half and nine checks the first time, and later hid finding 4.

**2. Refused though right, with a note that can't be acted on: a handler's own law.** [handler-law.sw](SW-9352-probes/handler-law.sw): for `| pick options, resume => options.flatMap resume`, "picking gives each option's answers in turn" isn't by computing. Both sides print the same, and the note says that they were "moved to other abilities in different ways" and to "state this for a known call". The proof is `List.flatMapCong _ _ _ (y => rewrite Effect.translateNoOp _)`; `search` found `translateNoOp` for me; the message, the guide and `docs/syntax.md` don't name it. A clause that calls `resume` itself, [once](SW-9352-probes/handler-law-once.sw) or [twice](SW-9352-probes/handler-law-twice.sw), is fine. Handing `resume` to a list function is how one writes a search, so the guide should have this.

**3. Slow: `cases` splits what has nothing to do with the goal.**
- Failing: [cases-wanders.sw](SW-9352-probes/cases-wanders.sw) wants the first of five conditions and takes 18 s to refuse, having split the person's skills and the shift. By hand it is one line ([cases-right.sw](SW-9352-probes/cases-right.sw), 0.2 s). The note about what it split is good.
- Succeeding: four `cases` in `linesGrow` take 22 s and 225 million steps; as lemmas of their own, with nothing else in scope, the whole namespace is quick. [slow-right-cases.patch](SW-9352-probes/slow-right-cases.patch) brings them back. I don't have a small program.

**4. `match h: f x` sometimes leaves `f x` in the goal, and says nothing.** [match-keeps-goal.sw](SW-9352-probes/match-keeps-goal.sw): where `f x` computes to a pair, the goal keeps `(f x).snd`; where it is stuck ([match-replaces-goal.sw](SW-9352-probes/match-replaces-goal.sw)) it becomes `(first, more).snd`. With a `?` in the arm there is no W-MATCH-NOT-FOUND. In the program this changed under my hands: a new optional word in the line parser, and the goal of `accepted` was no longer replaced ([match-no-longer-replaces.patch](SW-9352-probes/match-no-longer-replaces.patch)). *Judgement*: the same cause; I haven't shown it. Finding 1 then hid it.

**5. Slow: a wrong step in the middle.** `rewrite same` for `Eq.flipped same` in `checkExact` is refused after 37 to 49 s; right, the proof takes 4.5 s. [slow-wrong-step.patch](SW-9352-probes/slow-wrong-step.patch). The brief told me of this for a *last* step; this one is in the middle.

**6. Misleading: small ones.**
- One mistake inside an `ability` and every use says "`Choose` isn't an ability" ([ability-cascade.sw](SW-9352-probes/ability-cascade.sw)); I had seven.
- An arm after a one-line inner `match` is read as the inner one's. With an operation's arm the message is "`State.put` is a qualified name, which can't be used here" ([dangling-arm.sw.txt](SW-9352-probes/dangling-arm.sw.txt)).
- `cut.small`, a proof, is refused since "`small` is data" ([prop-elim.sw](SW-9352-probes/prop-elim.sw)). A pattern gets it out; the message doesn't say so.
- `| byComputing =>` as a pattern quietly makes a variable of that name ([pattern-by-computing.sw](SW-9352-probes/pattern-by-computing.sw)).
- `List.All (Near 3) xs` is refused for a proposition that is a record and accepted for a `def` ([partial-record-prop.sw](SW-9352-probes/partial-record-prop.sw)); "needs 2 argument(s)" doesn't suggest a lambda.
- `import Rota.Choose (giveUp)` says that there is none, not that it is in `Rota.Choose.Choose`.

**7. Missing in the library**, as far as `search` shows:
- `(xs ++ ys).isEmpty ↔ xs.isEmpty ∧ ys.isEmpty`, and the same for `filterMap` and `flatMap`. A list of complaints that must be empty is an ordinary way to write a check.
- Two different members of a list are in `xs.pairs` one way round or the other.
- The list of all answers of a choosing ability, with its laws (above).

**Is it known?** I searched the board's titles after the program was done. 5 is SW-9341 (in review), if its fix covers a middle step. 3 is the kind of SW-8818 (done) and SW-8686 (open). The inner `match` was in trial 20, where the message was exact; with a qualified name it isn't. I found nothing for 1, 2, 4 and the rest.

## What went well

- **The ability**, as above, natively and in JavaScript alike.
- **Lists with conditions**: `[if … => Away, for other in own, if … => TooClose other]` is the rules as one would say them, and the same list serves the search, the explanation and `check`.
- **Proofs about the code as written.** Seven rules, each tied to its meaning, in about 140 lines.
- **The change** left the statements of (b), (c) and (d) untouched.
- **Parse and name errors** nearly always said what to write.
