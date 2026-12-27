# One law of each kind, whatever else the program performs (SW-8783)

**Status:** design note, 27 December 2026. Waiting for Matt's answers (§8).
A paper lane: nothing in the library or the compiler was changed. Probes ran
with the compiler of batch 89 and a scratch copy of its library; three are
kept beside [laws-across-abilities.md](laws-across-abilities.md), whose
§§2 to 4, 8 and 9 this follows on from. Labels: **[measured]** (a program
here was checked), **[read]** (the code or a doc), **[judged]** (not run).

## In short

**The problem.** Whoever proves something of a service picks each law from a
family. "More follows the transaction" is six laws: one if the handler only
uses the database, another if it reads the clock, others if it calls a
service, is a worker, or calls but reads no clock. The library has 101 public
names of 16 kinds, 15 of them families like this one, and each new ability
would add to most of them.

**The change.** Every theorem about a handler is about the same run, which
answers *everything* a handler may ask of the outside: the time, the calls,
the random bytes. They come as one value, `around`. A handler that asks for
none of them is run the same way and never looks. Then one law of each kind
is enough, and the 101 names become 28.

**What a writer gains.** No choosing by abilities, and no change of law when a
handler begins to read the clock. Chapter 16's booking, today:

```
theorem askedSteps ∀ (api: Origin) (id: Nat): Sql.StepsCalling Course.Fits (() => asked api id) :=
  Sql.StepsCalling.callThenSql [call := () => ask api id] [next := linked id] (match …)

theorem bookedKeeps ∀ … (way: Sql.Way) (now: Instant) (answers: Client.Answers) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => booked api new)) :=
  Sql.keepsThenCallingNoClock [next := asked api] (heldGives course way new.guest before) (id _ => askedSteps api id)
```

and with this design. The names are proposals. The shapes are what checked,
except that `.part` and `outside` each still took one more argument, a fact
about the row that stage 1 has the compiler prove:

```
theorem askedSteps ∀ (api: Origin) (id: Nat): Sql.Steps Course.Fits (() => asked api id) :=
  Sql.Steps.bind Sql.Steps.outside (answer => (linkedSteps id answer).part)

theorem bookedKeeps ∀ … (way: Sql.Way) (around: Sql.Around) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.outcome around (() => booked api new)) :=
  Sql.keepsThen [next := asked api] (heldGives course way new.guest around before).part (id _ => askedSteps api id)
```

**What it costs.** Every handler's theorem has `around` in it, the simplest
too. A part whose type names fewer abilities than the whole needs the word
`.part`. And that word is only as short as this once the compiler proves one
small fact by itself (stage 1); today the writer would have to add a `match`
of three or four lines, because `cases` is dear there or fails (§5).

## 1. The families today

Public names only; the laws' own lemmas (`…From`, `Sql.Stepping.…`) aren't
counted **[read, counted by script]**. *Guide* is how many of them chapters 15
and 16 name; *trials* how many of them the programs and probes of trials 11 to
16 name, as they stand in the scratch folders, without their copies of the
library and the guide. Trial 15 used `keepsThenCallingAt`, which is gone since.

| Kind | Names today | Told apart by | Guide | Trials | After |
|---|---|---|---|---|---|
| The run: `outcome`, `…At`, `…From`, `…AtFrom`, `…Calling`, `…CallingNoClock`, `workerOutcome` | 7 | clock, bytes, calls, refusals | 7 | 4 | 1 |
| Carry a proof into a service that does more: `keepsWithClock`, `keepsAtWithCalls`, … | 11 | what the proof is about × what the service does × `keeps` or `keepsAnswering` | 7 | 2 | 1 |
| More follows the transaction: `keepsThenSteps`, `…StepsAt`, `…Calling`, `…Working`, two `…NoClock` | 6 | the rest's abilities | 6 | 0 | 1 |
| A route writes the answer: `keepsMapAnswer`, `…At`, `…Calling`, `…CallingNoClock` | 4 | the handler's | 4 | 1 | 1 |
| Step by step: `Steps`, `StepsWithClock`, `StepsCalling`, `WorkerSteps`, two `…ThroughFailures` | 6 | clock, calls, refusals; failures | 4 | 4 | 2 |
| Steps give `Sql.keeps`: `.keeps` | 6 | the same | 1 | 2 | 2 |
| `.bind` | 4 | clock, calls, refusals | 3 | 3 | 1 |
| `.mapAnswer` | 4 | the same | 3 | 1 | 1 |
| `.ifElse` | 3 | the same | 1 | 0 | 1 |
| Loops: `.map`, `.filterMap`, `.forEach`, `.flatMap`, `.foldLeft` | 16 | the same | 3 | 4 | 5 |
| A loop and what follows: `.mapThen`, … | 10 | clock | 0 | 0 | 5 |
| A call and what follows: `.call`, `.callNoClock`, `.callThenSql` | 6 | clock, refusals | 4 | 3 | 1 |
| Carry a part's steps: `.noCalls`, `.noCallsOrClock`, `.noCallsOrThrow`, `.onlySql`, `.withClock` | 8 | the part's abilities × the whole's | 6 | 4 | 1 |
| `.transaction`, `.transactionThen` | 4 | clock | 3 | 2 | 2 |
| `OnlyReads`, its `.keeps`, `.withClock` | 5 | clock | 2 | 2 | 2 |
| `Steps.never` (a program that can't refuse) | 1 | | 0 | 0 | 1 |
| **Total** | **101** | | **54** | **32** | **28** |

`Http` has no such copies: its laws about routes are about any row, `{e}`,
and take the statement as a function **[read]**. The loops with calls have no
`.flatMap` or `.foldLeft` today; one family would have them for every program.

Eleven files of `Sql` hold these laws and their neighbours, 4,579 lines with
their docs and 30 proofs that begin with `match reify`, most of them the same
induction over every operation in another row **[read]**.

## 2. Why there is a copy for each set, and what is different here

A handler whose type names fewer abilities than the statement is *moved* into
the statement's row, `translate m c`. What stopped one law before:

1. two moves in a row aren't one move by computing (§2 of the earlier note);
2. a move of a sequence isn't the sequence of the moves by computing (its §9);
3. a program that has *exactly* the law's row isn't moved at all, so the same
   handler is met in two shapes.

(1) and (2) are true equations, and provable for all rows at once. The
earlier note had both, and found that each leaves something over: after (1),
that the joined mapping is the direct one, ability by ability; after (2), a
law about `bind (translate m₁ first) next` for a goal in another shape. Two
things are different here **[measured]**:

- **Everything is moved, always.** The one row holds all that the library
  answers, and one ability more that no program performs. So no handler has
  exactly that row, and there is one shape: `translate m program`. (3) is
  gone.
- **The law is about any `m`.** It takes the mapping, and the program's own
  row, as implicit arguments, which the checker reads off the goal. So one
  law fits a program of any abilities, and `translateBind` is used inside its
  proof, where the writer doesn't see it.

What is left of (1) is the word `.part`: see §4.

## 3. The design

```
--| What is outside the handler and its database.
type Around = { now: Instant, answers: Client.Answers, source: Entropy.Source }

--| What comes of a handler, whatever it performs.
def outcome (around: Around) (service: () → {Beside, Client, Clock, Entropy, Sql db, Fail, Throw r} a):
    () → {Sql db} Result (Result a r) Text := …

--| Each write keeps the rule from any state that does, whatever anything else is answered.
def Steps (rule: db → Prop) (prog: () → {Beside, Client, Clock, Entropy, Sql db, Fail, Throw r} a): Prop := …
```

`Beside` is the ability that nobody performs. A writer never names this row:
`outcome around (() => booked api new)` is written as today, and the compiler
moves the handler. In `Steps` a call is followed with every reply it could
get, `answer => …`, where `StepsCalling` has `answers made => …`; as today's
theorem is about every `answers` and every count, neither asks more
**[judged]**. A worker is a handler that never refuses, so it needs no family.

A law, whole **[measured]**. `Moved P m c` is `P (() => translate m c)`:

```
theorem keepsThen ∀ [op: Type] [res: op → Type] [rule: db → Prop] [r: Type] [gives: b → Prop] [start: db]
    [way: Sql.Way] [around: Around] [moving: SigMap op res _ _] [first: Comp op res b] [next: b → Comp op res a]
    (kept: Moved (Gives [r := r] rule gives start way around) moving first)
    (after: ∀ (x: b) => gives x → Moved (Steps [r := r] rule) moving (next x)):
    Moved (Keeps [r := r] rule start way around) moving (bind first next)
```

Each law is proved once for the whole row, by one induction over its
operations, and lifted to any row in a line or two by a lemma that serves all
of them. `first` may read the clock or call; the six laws of today take a
first part that only uses the database **[read]**. The scratch file has 3 inductions over every operation where today's
laws have about 30; it hasn't all of the laws (§5).

**The part.** Where a piece of the program names fewer abilities than the
whole, the piece is moved twice, and its own theorem is about one move:

```
theorem movedPart ∀ … [of: (() → Comp op3 res3 a) → Prop] [inner …] [outer …] [own …] [part: Comp op1 res1 a]
    (each: ∀ (o: op1) => OneMove a inner outer own o) (holds: Moved of own part):
    Moved of outer (translate inner part)
```

This one law is behind all of `keepsWithClock` to `keepsAnsweringWithClockAndEntropy`
and `.noCalls` to `.onlySql`: `of` is any statement whatever. `each` says that
the two moves are one at each operation. For rows that are known it is true
by computing, one line for each ability.

## 4. Three programs

The laws have the proposed names here, and `.part` stands for the law with its
`each` proved. In what was checked, `each` is a `cases` in the worker and a
`match` in the move, and the laws are called `Sql.One.keepsPart` and so on.

**Chapter 15's workshop** **[measured: the example file with its tests left
out, both handlers, the service]**. The handlers' theorems gain `around`; their
proofs are unchanged, to the letter. The service's theorem gains two lines,
since the routes' own row has to be named once:

```
  Http.Routes.everyHandler _ request
    (answer =>
      let service: () → {Sql Shop, Fail, Throw ApiError} Response := () => answer ()
      Sql.keeps rule shop way (Sql.outcome around (() => service ())))
    (error => before)
    (Route.handles books, Route.handles ((id, bill) => finishes id bill), Route.handles (owner => before), …)
```

These two lines are all that it costs a service whose handlers have one row. Without the
annotation the row isn't worked out, and the refusal's note is about moves.

**Chapter 16's worker** **[measured, `collectSteps`, `roundSteps`,
`roundKeepsPaid`]**. The proof is today's without `answers made`, and the
call's law is `bind`, `outside` and `part`:

```
theorem collectSteps ∀ [r: Type] [rule: Bakery → Prop] (settles: KeptBySettle rule) (api: Origin) (order: Nat):
    Sql.Steps [r := r] rule (() => collect api order) :=
  now way kept =>
    match (orderBy order).first.means way now with
      …
      | False => Sql.Steps.bind (Sql.Steps.outside [part := ask api row]) (answer =>
        (answeredSteps settles order answer).part)

theorem roundSteps ∀ … := now way kept => Sql.Steps.filterMap (order => collectSteps settles api order.id)
```

`r` is written, as in `Sql.outcome [r := …]` today for a handler that never
refuses. A loop over the bare name of a function that performs less,
`ids.forEach (noted api)`, fits the law too, with `.part` (`roundSteps` in the
course's file); today it fits none **[measured]**.

**Trial 16's move** **[measured in its project]**. `moved` reads the clock and
gives the time to `movedAt`, one transaction:

```
theorem movedKeeps ∀ … (kept: Sql.keeps rule house way (Sql.outcome around (() => movedAt around.now product from to pieces))):
    Sql.keeps rule house way (Sql.outcome around (() => moved product from to pieces)) :=
  kept.part
```

Today it is `Sql.keepsWithClock kept`, and would be `Sql.keepsAtWithCalls
(Sql.keepsWithClock kept)` once another handler calls.

## 5. What was found wrong, and what wasn't tried

**`cases` is the wrong proof of `each`** **[measured]**. It was my first
choice, and it is what `Effect.passes` asks for today. In a theorem that has a
fact about a large handler in scope it reads that fact, and runs out: refused
for `movedKeeps` and for a handler that begins with an `if`. Written as a
`match` with `byComputing` for each ability, both check. Where `cases` is
enough, it is dear. Evaluation steps, in millions, of one program's proofs:

| | today | new, `cases` | new, `match` |
|---|---|---|---|
| `askedSteps` | 1.4 | 95.2 | 4.4 |
| `bookedKeeps` | 0.9 | 128.1 | 12.8 |
| the service | 3.4 | 67.4 | 7.6 |
| `heldGives` | 3.4 | 19.2 | 19.2 |

`heldGives` has no `.part`: 6 times is the price of the wide run for a
transaction. These are tenths of a second to 3 seconds each, on a loaded
machine.

**A handler that only reads** **[measured]**. `rule => cases` is chapter 15's
one-line proof for it. For chapter 16's `shown` it checks today, for
`Sql.Steps` (63 million steps) and for `Sql.StepsWithClock`, and is
refused for the one wide `Steps`, out of steps. The proof by `match` takes
1.9 million. The line has to keep working: this is a condition of stage 2.

**An ability of the program's own** isn't in the one row. A worker with
`Emit Text` is refused as it is today **[judged]**. The row can end in `| e`; the
*definition* then checks, but the inductions can't be written with `match
reify`, which takes a closed row. They would go over the computation itself
(G1 of the earlier note, §8). I tried only the first lines of one, and it
isn't shown that it works. Until then the user's own ability is handled before
`Sql.outcome`, as now.

**Not proved here:** `mapAnswer`, `ifElse`, `transaction`, `.flatMap`,
`.foldLeft` and the `…ThroughFailures` pair, for the wide row. Each has a proof
today of the same kind as those that were done **[judged]**. `keepsAnswering`
wants nothing of its own for `.part`, whose `of` is any statement. No example
program here draws random bytes; the run and its laws handle them.

**Messages** would show the wide row, with `Beside` in it, where a move is
explained. The compiler should print it as "the row of `Sql.outcome`".
**Loading** the wide laws took 2 minutes on a busy machine, most of it one
induction, `thenFrom`; that is once for each library build, and is to be
looked at in stage 3.

**Nothing gets weaker.** For a handler of any of today's rows the wide run
computes to today's run, and no law has a condition that today's hasn't: a
proof about every `around` is one about every time, all answers and any bytes
**[judged; the laws' statements were compared, the equalities not proved]**.

## 6. The other designs

| Design | What the writer sees | Verdict |
|---|---|---|
| **A. One wide run, laws about any move** (§3) | one name of each kind, `around`, `.part` | recommended **[measured]** |
| **B. Instances pick the member**: `Sql.keepsThen` finds the law for the row | one name; no `around` | An interface's parameters must be types, and a row or a mapping isn't one: `E-INTERFACE-SHAPE` **[measured]**. The copies stay in the library, and each new ability multiplies them. It would also treat an ability as a property of something other than an arrow, which D4186 refused |
| **C. A law over any row, the run given as a parameter** | one name; each service brings its run and a proof that it goes through a sequence in order | It is option C of the earlier note. The proof is an induction for each service, unless the library has the run, and then it is A. A's lemmas are of this form, so a service with a run of its own can use them **[judged]** |
| **D. `Steps` with the clock and the calls as optional parts** (flags) | one name, with the flags in every statement | The program's type still has to list a row, so one row for each setting: the copies return as cases of a proof **[judged]** |
| **E. Join moves in the kernel** (F of the earlier note) | today's names, fewer `NoClock` | 4 laws for 2 abilities and 12 for 3, not 1; the kernel changes. Still not worth it |
| **F. An open row, `{Sql db, Fail, Throw r \| e}`, and no wide one** | one name for steps | `Sql.Steps` has the `e` already. But a run must say how `e` is answered, so `outcome` needs the wide row or C. Later, together with A (stage 5) |

## 7. Stages

1. **The compiler proves "two moves are one" by itself**, for rows that are
   known: a `match` over the abilities with `byComputing` in each, which the
   kernel checks like any proof. The same for the other facts that
   hold at each operation by computing: `Alone`, which `outside` asks for (the
   operation doesn't touch the database), and `Effect.HandsOn`, which
   `Effect.passes` asks for. It would be an automatic argument, for these
   library definitions only. Alone it makes the `cases` go from every
   `Effect.passes` in a program. No new syntax, nothing trusted. *Also
   general:* `cases` shouldn't read facts that can't bear on the goal; a
   ticket of its own.
2. **One `Steps`**, with its laws, and `.part` and `.outside`. First thing in
   the lane: `rule => cases` for a handler that only reads, on the examples of
   chapters 15 and 16; if it can't be made to work, stop and report. Removes
   the families of steps: 73 names become 24, counting `Steps.never`.
3. **One run**, `Sql.outcome around`, with `keepsThen`, `keepsMapAnswer` and
   `.part` for `Sql.keeps`. 28 names become 4.
4. **The guide**: chapter 16's two tables ("carry it with" and "the theorem is
   about") go, and with them "take one of them, not two in a row", the
   `NoClock` rule and the advice to give a loop a lambda. A trial by a
   newcomer after it.
5. **A row that ends in `e`** (probed since: §9), so that a worker may log: a probe of one
   induction over the computation first.

Stage 2 is of use without 3: `Steps.keeps` can give each of today's runs, with
an equation for each until stage 3 removes them **[judged]**. A
new ability of the library's would then add a line to the row, a field to
`Around` and a case to each induction, and no name.

## 8. For Matt

1. **Every handler's theorem has `around` in it, also where the handler only
   uses the database?** That is the price of one law: `(around: Sql.Around)`
   among the parameters, and `Sql.outcome around (…)`. Not doing so keeps two
   runs, and with them the laws that carry a proof from one to the other.
   **Recommended: yes.** (The time and the answers could instead go into
   `way`, "what the database is free to choose", so that nothing is added to a
   statement. It isn't tried, and it mixes the database's choices with the
   world's. Recommended: a value of its own.)
2. **The names:** the short ones stay and mean the general law
   (`Sql.outcome`, `Sql.Steps`, `Sql.keepsMapAnswer`), the new ones are
   `Sql.Around`, `Sql.keepsThen`, `.part` and `Sql.Steps.outside`, and the
   others are deleted. **Recommended: yes.**

The work can begin with stage 1 whatever the answers are.

## 9. A row that ends in a variable (SW-8821)

*Added 27 December 2026, a probe after the
[review](../reviews/SW-8783-one-law-review.md). Compiler of batch 89, scratch
library; nothing in the repo's library was changed. Kept beside the others:
[open-row-library.sw.txt](laws-across-abilities/open-row-library.sw.txt) and
[open-row-worker.sw.txt](laws-across-abilities/open-row-worker.sw.txt).*

**Yes, for the steps.** One induction over the computation itself gives the
laws for `{Sql db, Fail, Throw r | e}`, whatever `e` is, with nothing added to
the language. A worker may have an ability of its own: chapter 16's worker
with `Emit Text` is proved down to `Sql.keeps` of today's run. `Beside`
isn't gone: it stays in the row that the laws name. **The run**
(`outcome around`) isn't helped: it has to say how `e` is answered.

**The definition has to change.** Today's `Sql.Steps`, with its `e`, is enough
for `bind` and the loops **[measured, for every `e`]**. It isn't for a part
proved in a smaller row: `answered`'s `e` is empty, the worker's is
`{Client, Clock}`, and the proof ran past 250 million steps before I stopped
it. Today's steps are a computation in `e` that gives a proposition; the new
ones are a fold straight into a proposition, which also says what holds of the
result:

    def To [e] (rule: db → Prop) (ends: a → Prop) (prog: () → {Sql db, Fail, Throw r, Beside | e} a): Prop

`Steps rule` is `To rule (_ => True)`. The new steps give today's
`Sql.StepsCalling` **[measured, `callingFromOpen`]**, so they claim no less;
with one case answered wrongly that proof is refused. The other direction, and
failures (`…ThroughFailures`), weren't tried.

**What is asked of an operation in `e`:** that the rest keeps the rule for any
answer. That is right even if its handler writes to the database, because
`Steps` is only about the program's own writes. The condition belongs to the
law about that handler: what it does must keep the rule too. `Handled.logged`
is that law for a log, with `writes: ∀ line => Steps rule (() => write line)`
**[measured as a law; I didn't get it applied to a program whose log goes to
the database]**.

**Why `Beside` stays.** A program with exactly the row of the law isn't
moved, and a law about moved programs doesn't fit it (§2, 3): without `Beside`,
chapter 16's `linked`, `{Sql Course, Fail, Throw ApiError}`, is refused. The
other way is two laws of each kind. Today's runs never meet it, as the law
from steps to `Sql.keeps` is about the program's own row; the wide run would
keep it, since `keepsThen` is about moved programs too **[judged]**.

**A proof in a smaller row** needs `.part`, once, and nothing else, also where
the two rows have different `e`s: `askedSteps`, about `{Client, …}`, is used
in a handler that reads the clock.

**Cost**, in millions of steps. Both columns of new laws use
`o => cases o then byComputing` for each part. Today's are the chapters' own
proofs.

| | today | wide row | open row |
|---|---|---|---|
| `askedSteps` | 1.4 | 30.3 | 10.1 |
| `linkedSteps` | | 0.57 | 0.12 |
| `shownSteps`, by `match` | | 1.9 | 0.16 |
| `shown` by `rule => cases` | 63 | refused | 60.5 |
| the worker: `answeredSteps` | 3.5 | 7.6 | 1.3 |
| `collectSteps` | 7.7 | 85.7 | 46.9 |
| `roundSteps` | 1.6 | 0.63 | 0.28 |
| with `Emit Text`: `collectLoggedSteps`, `roundLoggedSteps` | can't | can't | 53.6, 0.65 |

The laws of steps are 17 declarations in 200 lines, 1.2 million steps
together; only one of them, `askingOn`, knows the database's operations.
The logging worker's last two inductions, over closed rows, cost 46.2 and
15.2 million, once; in the library they would be the handler's law and the
run's.

**Errors are no better** **[measured]**. `.part` forgotten: "`Empty` here, but
`{Client}` is expected", then two statements that print alike. Forgotten in a
handler that reads the clock: a mismatch with five notes, the first "they first
differ at `Clock` against `Client`". One `.part` too many: "`o` can't be split:
its type `_op1` isn't data", in 2 seconds rather than a minute. And
`Steps.bind` doesn't fit where the first part's first operation is already
known, since the goal has computed past the sequence; there the proof takes
the step (`now kept => …`), as today.

**What follows.**

- *Stage 2* is built on the open row: `To`, `stepOn`, `bindFrom`, `partFrom`,
  and the loops from `bind`. The induction for `bind` over the wide row, and the
  review's bridge for a handler that only reads, aren't needed; its condition,
  that `rule => cases` keeps working, is met. A new ability of the library's
  changes no law of steps. The messages the review asks for are still to do.
- *Stage 3* keeps closed rows: one law from steps to `Sql.keeps` for each run
  there is. That is one with the wide run, two with the review's A′.
- *Stage 5* is no stage of its own. What is left of it is a law for a handler
  of the user's: `runAny`, one induction for all handlers, from which a
  handler without a state takes one case for each ability.
- *Stage 1* is as it was: `each` is the same phrase at the same places.
