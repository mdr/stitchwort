# Review: one law of each kind (SW-8783)

27 December 2026. An independent review of
[one-law-of-each-kind.md](../proposals/one-law-of-each-kind.md), from the
author's scratch library (`Sql.One`, kept as
`docs/proposals/laws-across-abilities/one-law-library.sw.txt`), his probes and
thirteen programs of my own, checked with the compiler of batch 89. Two of mine
are kept in [SW-8783-one-law-review/](SW-8783-one-law-review/). Labels:
**[measured]** a program here was checked; **[read]** the code; **[judged]**
not run.

## Verdict: build it, changed

The statements are right: the wide run is today's run and the wide steps are
today's steps, and I proved that for four members rather than argued it
(finding 1). Nothing in trials 11 to 16 is lost, and the laws the paper left
unproved come from today's by two short bridges (finding 4). Three things
should change:

1. **`around` needn't be in a theorem about a handler that only uses the
   database.** One equation carries such a theorem to the wide run and back.
   It is one law, not a family, because there is only one row to carry to.
   The paper's question 1 to Matt gave him no such choice (finding 2).
2. **The wide run's cost grows faster than the number of abilities**, for
   every proof about a whole transaction, also of a handler that uses none of
   them: 3.4, 4.7, 7.4 and 19.2 million steps for 2, 3, 4 and 6 handlers
   round the program. A seventh ability would cost every such proof again
   (finding 3). With change 1 those proofs stay at 3.4.
3. **Stage 1 is smaller than the paper has it, and its errors are the real
   work.** The fact that `.part` needs is proved today by a phrase that is in
   the language, `o => cases o then byComputing`, where plain `cases` is
   refused. What a writer meets when `.part` is missing or one too many is
   not usable yet: a mismatch between two names of moves, or a minute and a
   note about rows (findings 5 and 6).

## Findings, by weight

### 1. The statements are right [measured]

`equalities.sw.txt`, 232 lines, checks in 42 s. Each is an induction over the
program, of the kind `Sql.piecesWithClock` is today.

| Today | Wide | Proved |
|---|---|---|
| `Sql.outcome service`, a handler of `{Throw r, Fail, Sql db}` | `Sql.One.outcome around (() => service ())` | `Sql.pieces` of the two are equal (`wideRun`); so `Sql.keeps`, `keepsAnswering` and `keepsGiving` each follow from the other, both ways (`toWide`, `fromWide`) |
| `Sql.outcomeCalling now answers service` | the same with `{ now, answers, source }` | `Sql.pieces` equal, for any `source` (`wideCalling`). The handlers are in another order there (calls innermost today, refusals innermost in the wide run); it makes no difference |
| `Sql.Steps rule prog`, `{Sql db, Fail, Throw r}` | `Follows rule (() => prog ())` | each gives the other (`stepsToWide`, `stepsFromWide`) |
| `Sql.StepsCalling rule prog` | `Follows rule (() => prog ())` | the wide one gives today's (`callingFromWide`) |

A control: with the clock answered wrongly in one case of `wideCalling` the
file is refused, so the equations aren't empty.

- **A call followed with any reply, where today it is `answers made =>`.**
  Nothing is lost. For a program that calls twice, or in a loop, `answers`
  and `made` range over everything, so the second call may be answered
  anything whatever the first was; `callingFromWide` is that, checked. The
  other way (today's gives the wide one) I did not prove: it needs a lemma
  that `answers` before `made` is never looked at. It only matters while both
  exist **[judged]**.
- **Not vacuous.** `Follows` is `Sql.Steps` itself at the wide row **[read]**,
  so a write is asked the same thing. A program that never gives a value
  (it fails or refuses) asks nothing after that point, as today. `Beside`'s
  one operation answers `()` and nobody performs it. `Around.now` is one
  time for the whole run, as `Sql.outcomeAt`'s is; the steps are followed
  with any time at each reading, as `Sql.StepsWithClock` does.
- **A worker.** Today `Sql.workerOutcome` has the refusal type `Empty`, so its
  type says a worker never refuses. The wide run takes any `r`, and the
  author's file writes `[r := Text]`. Say `[r := Empty]` in the guide, or the
  answer's type claims less than today's.

Before stage 3 deletes today's runs, these equations belong in the lane that
deletes them, one for each run that goes: afterwards there is nothing to
compare with.

### 2. `around` in the simple theorems isn't forced [measured]

The paper: "Not doing so keeps two runs, and with them the laws that carry a
proof from one to the other." There is one such law, and it is `wideRun`
above: 40 lines, proved once. It serves `Sql.keeps`, `keepsAnswering` and
`keepsGiving` alike, since all three are said of `Sql.pieces`. Today's eleven
come from sources times targets; with one wide row there is one target.

So there is a second option for Matt's question 1:

| | A: one run (the paper) | A′: the wide run, and `Sql.outcome` for a handler of `{Sql db, Fail, Throw r}` |
|---|---|---|
| Chapter 15 (a service that only uses the database) | every theorem gains `around` | unchanged |
| A transaction that decides, such as `heldGives` | 19.2 M steps | 3.4 M, as today |
| When the service first reads the clock or calls | nothing changes | each such theorem is carried with one word (in A it needs `.part` at the same place, as the author's `givesPart (heldGives …)` shows) |
| Names | 28 | 29 or 30 |
| What the writer chooses | nothing | one of two runs, by "only the database, or more" |

A′ can be added to A later without changing A, so A is not a trap. My
recommendation is A′: the choice is the one a writer already makes when
typing the handler, chapter 15 stays the simple chapter, and finding 3's cost
falls on the handlers that use the abilities. It is Matt's.

### 3. The cost grows faster than the number of abilities [measured]

The same proof of `heldGives` (a transaction; the handler performs
`{Sql, Fail, Throw}` only), with the run changed:

| Run | Handlers round the program | Steps |
|---|---|---|
| `Sql.outcome` | 2 | 3.39 M |
| `Sql.outcomeAt` | 3 | 4.69 M |
| `Sql.outcomeCalling`, `Sql.outcomeAtFrom` | 4 | 7.39 M, 7.47 M |
| `Sql.One.outcome` | 6 | 19.20 M |

Each handler added costs more than the one before: 1.3, 2.7, then 11.8 for
two. On that curve a seventh (logging, the environment, files) is about
30 M for every proof of this kind in every service **[judged from the four
points]**. The paper's "6 times is the price of the wide run" is right for
today and understates the direction. Proofs by steps don't pay this: they
never run the handlers (`linkedSteps` 0.57 M either way).

The one-line `rule => cases` for a handler that only reads: refused for the
wide steps here too (187 M steps, then `E-CASES-BUDGET`). It needn't be made
to work there: see finding 4. I read the failure as a sign that the wide row
is the wrong place for `cases`, not that the row is wrong.

### 4. The laws left unproved come from today's, by two bridges [measured]

`bridge.sw.txt`. `stepsToWide` and `stepsFromWide` (finding 1) carry steps
between the narrowest row and the wide one. With them:

- **A handler that only reads** keeps chapter 15's line where it is today,
  `theorem shownReads …: Sql.OnlyReads (() => shown id) := rule => cases`
  (63 M steps, as today), and `stepsWide (shownReads id rule)` is its wide
  steps (0.2 M). The paper's condition for stage 2 is met without touching
  `cases`.
- **`Sql.Steps.transaction`**, which the paper didn't prove for the wide row,
  is today's law between the two bridges: a transaction's body has the
  narrowest row by its type. `swapThenAskSteps` is a transaction proved step
  by step, then a call, 12.9 M steps.

So stage 2 needs no new induction for `transaction`, `OnlyReads` or
`Steps.never`; `mapAnswer`, `ifElse`, `.flatMap`, `.foldLeft` and the
`…ThroughFailures` pair are still to do, and I didn't try them.

### 5. Stage 1: sound, and there is a phrase for it today [measured]

The idea is sound: what the compiler would write is a proof the kernel
checks, of a fact that is true by computing for each ability of a row that
is known. What I'd change:

- **The language has it.** `followsPart steps (o => cases o then byComputing)`
  splits the operation and nothing else. The author's course file checks with
  every `cases` so replaced, and so does `earlyKeeps`, where plain `cases` is
  refused (18.5 M). Millions of steps:

  | | today | `cases` | `o => cases o then byComputing` | `match` by hand |
  |---|---|---|---|---|
  | `askedSteps` | 1.4 | 95.2 | 30.3 | 4.4 |
  | `bookedKeeps` | 0.9 | 128.1 | 37.6 | 12.8 |
  | the service | 3.4 | 67.4 | 18.0 | 7.6 |
  | `notedSteps` | | 49.6 | 16.1 | 3.2 |

  So stage 1 buys a word saved and 3 to 7 times fewer steps, not the
  possibility. Stage 2 can be built and tried before it.
- **"For these library definitions only" is the weak part.** Three names
  (`OneMove`, `Alone`, `Effect.HandsOn`) known to the compiler is a special
  case that the next law of this kind extends. The general form is an
  argument whose default is worked out where the call is written, when the
  rows are known; today a default is checked once at the declaration
  (docs/syntax.md, "Parameter defaults"), and `auto` only finds `Decidable`
  instances. That is a change to the language, so Matt's; I'd put the choice
  to him rather than take the special case as given.
- **Rows that aren't known.** In a function over `| e` the fact can't be
  computed. Stage 1 must say what it does then; the present behaviour is the
  second error below.

### 6. What the writer sees [measured]

Each is the author's course file with one line changed.

**`.part` forgotten** (`answer => linkedSteps id answer`), and the same at a
route (`Route.handles (id => shownKeeps …)`):

```
[E-TYPE-MISMATCH] Error: `Std.Effect.sigCompose Std.Effect.sigLeft Std.Effect.sigRight` here, but `Std.Effect.sigLeft` is expected
    Note 1: expected: Std.Effect.Always (it => it) (Sql.Stepping.steps False (x => x.Fits) (_ => linked id answer))
               found: Follows Course.Fits (_ => linked id answer)
```

The two lines of Note 1 are the same statement to a reader, and nothing says
"a part that performs less".

**`.part` where it isn't needed** (`followsPart (askedSteps api id) cases`,
the part has the handler's row): a minute more than the file takes otherwise, over 500 million steps, then

```
[E-CASES-BUDGET] Error: `cases` took more than 20,000,000 evaluation steps without closing every case
    Note: the goal has an ability row that isn't known yet here, so `cases` splits on the operations of every row it could be. State what this `cases` proves as a theorem of its own, …
```

The advice is wrong here: the cure is to delete a word.

**The service without its two lines** (`let service := answer`): a mismatch
whose third note prints the wide row, `{Fail, Throw ApiError, Clock,
Std.Entropy, Client, Sql Course, Sql.One.Beside}`, and advises "Name [that
row] in the program's own type and nothing is moved". A writer who does so
has a handler that no law fits: with `asked` given the wide row,
`outside cases` is `E-CASES: found nothing to split on` **[measured]**. The
design rests on no program having that row, so `Beside` must be unnameable
and no message may suggest it.

**A worker without `[r := …]`**: `E-UNSOLVED`, and its note is good ("the
program given never performs `Throw`, so nothing says what `r` is … give it
with `[r := T]`").

Before stage 2 is called done, the first three need messages of their own:
"this proof is about a part that performs less than the handler: `.part`",
"this is already in the handler's row: no `.part`", and the row printed as
"the row of `Sql.outcome`", as the paper says.

### 7. Beyond the three programs [read, one measured]

I read what trials 11 to 16 state with these laws (the author's `t.txt`).

- `Sql.everyMixtureKeeps` takes `serve: request → () → {Sql db} a`; the
  trials' `play` gives each kind of turn its run (`Serving time answers
  request`, `Working time answers`). With one run a turn is `(around,
  request)` and workers and requests share it: shorter than today.
- `Sql.everyOrder` in tests runs `Clock.fixed now (() => Client.given slow
  …)`. With the wide run a test would build an `Around`, source included;
  `Around` needs a way to be made from a time and answers alone.
- `keepsAnswering`, a handler that throws after a write, an idempotent
  request: all are said of `Sql.pieces` of a run, and finding 1's equation is
  about that, so they carry.
- The likeliest breaker, a transaction proved by steps inside a handler that
  calls: tried, works (finding 4).
- Not better than today: a worker with `Emit`, as the paper says.

I did not rewrite a whole trial in the wide form.

### 8. Designs the paper missed [judged]

- **A′** (finding 2) is the one I'd take.
- **Probe the open row before stage 2, not at stage 5.** `Follows` is
  `Sql.Steps [e := …]` at one `e`. If an induction over the computation
  itself works for any `e` (the paper tried "only the first lines of one"),
  the laws of steps hold in every row, `Beside` isn't needed for them, and a
  worker may log. Stage 2 writes three inductions over the closed wide row
  that this would replace. An hour's probe decides it; the spelling a writer
  uses is the same either way.
- **Moves as data, so that two moves compute to one**: the root of `.part`.
  The elaborator builds moves from `sigLeft`, `sigRight` and `sigCompose`
  (they show in the errors). A representation in which a composite of known
  moves normalises would remove `.part` and stage 1 together. It is a large
  change to the elaborator and I can't say that it works; not now.

### 9. Smaller

- The count "28" is of proposed names; with `.part` for three statements
  (`followsPart`, `givesPart`, `keepsPart` in the scratch library) written as
  one `.part`, the method has to be found for each statement's head. Not
  shown to work as one name.
- Loading: `stepsToWide` alone is 70 M steps; the wide inductions are of that
  size each. The paper's two minutes is believable and is paid by every
  library build.
- The control's error (finding 1) says the sides "first differ at `Succ
  soFar` against `soFar + 1`", which isn't the difference. A ticket for the
  message, not for this design.

## What must change

**Before stage 1:** decide with Matt whether it is a special case for three
definitions or a default worked out at the call (finding 5). Either way it
must define what happens when a row isn't known, and when the part already
has the handler's row.

**Before stage 2:** the open-row probe (finding 8); the three messages
(finding 6); `OnlyReads` and `transaction` by the bridges (finding 4);
`Beside` unnameable.

**Before stage 3:** Matt's answer on A or A′ (finding 2); the equations of
finding 1 proved for each run that is deleted, in that lane.

## Not settled

- Today's `StepsCalling` gives the wide steps (the direction not proved).
- The cost of a seventh ability: extrapolated from four points, not built.
- `mapAnswer`, `ifElse`, `.flatMap`, `.foldLeft`, `…ThroughFailures` for the
  wide row; random bytes in any program.
- Whether one `.part` can serve every statement.
- No trial was rewritten whole.
