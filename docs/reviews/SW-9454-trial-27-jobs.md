# Trial 27: a job runner with abilities of its own (SW-9454)

2 January 2027, commit 0872b801e8, one worker. Written from the guide, `docs/syntax.md`, `doc`, `search` and the
compiler's messages; the library's source and the board were opened only for the "known" remarks at the end of each
finding. Project: [SW-9454-jobs](SW-9454-jobs), small programs: [SW-9454-probes](SW-9454-probes).

## Verdict

**Would I use it for this?** Yes. The runner names three abilities and nothing else, and the same 30 lines ran under a
pretend world, a printing log, a time limit, a budget, a handler that never goes on and one that goes on twice, with
no change. All seven statements are proved about that runner under the pretend handlers, not about a copy, and three
of them, (c), (d) and (f), came out as laws of the handlers for *every* program, which I hadn't expected.

**Were abilities worth it against passing functions?** Yes, for two reasons I could point at. "Stop here" (the budget,
`--until`, cancelling a try) is a handler that doesn't go on; with functions passed in, the runner would have to ask
after every call. And `policy: (time, ready) → {Log} Nat` says in its type that a policy may log and do nothing else,
which is what the proofs of (d) and (g) rest on. For the clock alone, a function would have done.

**What would make me hesitate?** One proof step has to be built by hand for every function like the runner (finding
2); I can't keep a resume that still performs something, so no scheduler with threads (finding 3); and the statements
people are meant to read are laid out worst by the formatter (finding 6).

**No wrong answer was found**, by hand-written odd handlers or by 952 random programs (below).

## Measured

| Step | From | Took |
|---|---|---|
| Guide read, program drafted (during the build) | 12:32:52 | 3 min |
| First check to program running, its tests passing | 12:40:20 | 27 s |
| Timing on 5,000 jobs | 12:40:47 | 15 s |
| Proofs (a) to (g), Spec.sw, audit clean | 12:41 | 6 min |
| Handlers that misbehave, four runners | 12:47:22 | 1 min |
| Seven breaks, and the slow test they showed | 12:48:24 | 3.5 min |
| The addition: cancelling | 12:51:51 | 2.5 min |
| Random programs, deep programs, probes, library and board | 12:54:30 | 15 min |

About 29 minutes awake after the build, of the 80 allowed; 6 of 50 for proofs. The Mac didn't sleep.

| Lines | Before the addition | After | Lines that differ |
|---|---|---|---|
| Program (runner, handlers, policies, reading, commands) | 337 | 347 | 36 |
| Tests | 134 (18 tests) | 146 (20) | 14 |
| Spec.sw | 63 | 69 | 14 |
| Proofs | 409 | 434 | 89 |

| 5,000 jobs (`stats`), with loading and checking | Seconds | Memory |
|---|---|---|
| native | 0.97 | 470 MB |
| JavaScript | 1.07 | 448 MB |
| the machine | 4 | 457 MB |
| `--reference` | stopped at 2 GB after 13 s | |
| executable made by `build` (3.6 MB, built in 1.2 s) | 0.78 | |

Native and JavaScript printed the same last lines. `compare` on 5,000 jobs that all arrive at once: 1.4 s built.

**Checks over 10 s:** two, both with a wrong step of mine, and both known in kind. 15.8 s for `calc` steps with `_` for
the rest of the program (`E-CALC-STEP`), and 11.4 s for a file with a `rewrite` that ran out of budget. The proofs
when right: 3 to 5 s after an edit. The audit took 9.7 s.

## What is proved

In [Spec.sw](SW-9454-jobs/src/Jobs/Spec/Spec.sw), for every policy, all pauses and any jobs; `stitchwort audit`
passes all of them, none rests on a hole.

| | Statement | How |
|---|---|---|
| a | each job is in the result as often as in the file | induction on the queue |
| b | tries ≤ allowed | from the law of `runJob` |
| c | the log's times never go down, none after the end | for every program, by induction on its tree |
| d | clock = worked + waited, and worked = the sum of tries × duration | first half for every program |
| e | succeeds exactly if failures < allowed (after the addition: unless cancelled) | from the law of `runJob` |
| f | budget ≥ the work done: same world, same result | for every program |
| g | the same jobs succeed under any two policies, in some order (after the addition: of those nobody cancels) | both are the jobs that can succeed |

Not proved: that the runner respects priority, and the 1, 2, 4, … shape of the pauses. Both are only tested, and break
2 shows it.

## Findings, heaviest first

**1. Slow, and silent: after one wrong lemma, tests run 45 times slower.** `slow-after-wrong-lemma.sw`. A function's
`decreasing` proof uses a lemma. Right lemma: the test takes 0.18 s. Wrong lemma: the same test, 7.9 s, still passing. In the
project, `stitchwort test` went from 1 s to 15 s (22 s with the check) after break 5. The tests run on the reference
evaluator, for a good reason (a false proof can't be trusted by compiled code), but nothing says so. `--verbose`,
whose help promises "what ran natively, and why anything didn't", says "2 test(s) ran natively, 0 on the machine" of
18, and nothing at all when there is only the one test. I took it for a loop in my broken program. The line only says

    ✓ counts  ran  (assuming `halfSmaller`, which has an error (slow-after-wrong-lemma.sw:7:61))

Expected: "ran on the reference evaluator, which is much slower", once. Cost: 1.5 minutes. The reason is in a comment
in the driver (`run_relying`); I found no ticket.

**2. Missing: nothing takes `let x := call ()` apart under a handler.** `Proofs/Runner.sw`, from `onceOver` to the end of
`steps`. To say "running the queue is the wait, then the policy, then the job, then the rest" I had to write the three
continuations out again as functions of their own, a record of eleven fields and a five-line `calc`: about 65 lines, all of it a copy of `runQueue`'s body, to be edited with it. The law itself (`simulateThen`) is
one induction. Leaving the continuation as `_`, which is what one tries first, is refused after 15.8 s, since `_`
could be many functions:

    Note 5: they first differ at `_next ((handle …) world).snd` against `let x := policy (…).snd […]; _next₂ x`

Expected: a step like `match reify`, which splits off one operation, that splits off one *call*, given the handler's
"then" law. Cost: 1.5 minutes for me, but it is the part I'd dread in a longer function. The library has such laws for
single handlers (`State.runThen`); I found no ticket for the step itself.

(Since then, SW-9464: the `_` works where the laws are joined with `.trans`, rather than in a `calc` whose lines are `_`
too, or where `rewrite` uses them. `steps` in the project is now written so, 29 lines shorter, and the three functions
are gone; the guide shows the way in its chapter on proofs.)

**3. Missing: a resume that still performs something can't be kept.** `cascade.sw`, and `later.sw` for what works.

    [E-POSITIVITY] Error: `Thread` is used inside another type
     8 │ type Thread (e: Effects) = | Ended | Waits (go: () → {e} Thread e)
       │    field `go` has `Thread` inside `Effect.CompIn`, which is a definition, not a data type

Two threads that take turns are the example everyone knows of handlers, and it can be written only if each thread is
pure between its turns. The message explains the rule well but names no way round. Known: SW-7619, and SW-7676 for
`Partial`. In the same file a second error isn't one: "unknown name `e`" for the row variable of a function that
mentions the refused type. It goes away with the first. Cost: 1 minute.

**4. Misleading: "`Ask` isn't in the abilities of the enclosing function or handler", when it is.**
`emit-to-list-row.sw`, two cases.

    11 │ def count (): {Ask} Nat := (Emit.toList (() => noisy ())).fst.length
       │                                                ────┬───
       │                                                    ╰───── `Ask` isn't in the abilities of the enclosing function or handler
       │ Note: add `Ask` to the function's type (`-> {Ask …} …`), or handle it

`count` has `Ask`. The real reason is that `Emit.toList` takes a program with `Emit` only, and `Emit.toListIn` lets
others through. I made twelve variants before looking at `doc Emit.toList`, which says it in its second sentence.
`State.run` and `Fail.toResult` let other abilities through under their plain names, so one doesn't suspect the
function. The same words appear for `State.modify (+ ask 1)`, where the function must be pure and `let k := ask 1`
first is right; inside `main` the note even adds "handle `Ask` in it", below the handler that does. Expected: "`Emit.toList`
takes a function with `Emit` alone here; `Emit.toListIn` lets others through". Cost: 1 minute. I found no ticket.

**5. Missing: failing again from `Fail.recover`.** `recover-and-fail.sw`. `Fail.recover (why => Fail.fail "outer: ${why}")
(() => risky ())` is refused with `E-DUPLICATE`, "`Fail` appears twice in this row", at the *second* argument, which is
fine; its three notes are about row variables and giving "that argument an ability of its own". The way, `match
Fail.toResult … with`, isn't named, nor is `Fail.context`. Cost: half a minute. Near SW-7656 (a guide page for
wrappers that use and pass on one ability).

**6. Misleading to a reader: the formatter breaks a `∀` statement in the wrong places.** `forall-breaks-badly.sw`, and the
file people are meant to read, Spec.sw:

    ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job) => ∀ (outcome ∈ outcomes policy pauses
        jobs) => (outcome.job.cancelled = None
      → (outcome.ending.succeeded = True ↔ outcome.job.failures < outcome.job.allowed))

I had written a line for each `=>`. It joined them, then broke inside `outcomes policy pauses jobs`; in the probe,
inside `(outcome + pauses < 120)`. Expected: a break after `=>` before one inside brackets. SW-5231 is near (chains of `→`).

**7. Missing, small: what to do when a handler is given two abilities.** `two-abilities.sw`.

    [E-ABILITY] Error: a handler handles one ability
    16 │       | work n, resume => time => resume () (time + n)
       │         ──┬─  this operation is from a different ability

True, and no more. My clock and my work both move one time, so this is what one writes first. The way is a handler for
each with `State` shared between them; a note saying so would do. Known as a limit (docs/proposals/microservices.md).
Cost: under half a minute.

**8. Slow, small: 1,000,000 operations under handlers as JavaScript.** `deep.sw`, six kinds of handler: native 3 s and 848 MB,
the machine 6 s, JavaScript stopped at 20 s and 1.9 GB. At 20,000 all agree, in under a second.

**9. Missing: property tests.** The guide says there are none. Twenty lines with `Random` gave me four, each over 100 random
files, and a failing one printed both sides and the first difference, but not the smallest case.

## Looking for wrong answers

- By hand: 16 and 16 cases in `odd-handlers.sw` and `odd-handlers-2.sw`, 3 in `later.sw`: resuming twice, backwards, never, in
  one branch only, after another handler's failure, a failure inside a clause, a resume kept in a list or a map and run
  later and twice, arrays changed after the resume, state inside and outside the handler, an ability handled by a
  handler that performs it, `Each` with a log inside and outside. Native, the machine, JavaScript and `--reference` printed the same;
  eight of them through `stitchwort eval` too. I worked six out on paper, and they were right.
- At random: 952 programs of 4 to 16 lines (asks, state holding arrays, texts and nested arrays, failures, recovery,
  local recursion, functions that perform), each under two of nine handlers of mine
  and the library's for `State`, `Fail` and `Emit`, in a random order: no difference between the four runners. 84 more with `build --optimize` against `--reference`: no difference.
- A handler that goes on twice over an array gives `W-ARRAY-COPY`, which is right: each run needs its own.

The repository has its own fuzzers of this kind (docs/testing.md), so this is a second opinion, not new ground.

## The breaks

One at a time; five were asked for, two more were cheap.

| Break | Proof that noticed | Tests | Does the message lead there? |
|---|---|---|---|
| 1. a try too many | `steps`, the copy of `runQueue`'s body | 2 | Nearly: `(… + 1)` is in the label, among a lot else. Nine theorems listed as waiting on it, (b) among them |
| 2. the pause isn't limited | **none** | 1 | The test does: 5 tries, waited 15 against 11. I had proved nothing of pauses |
| 3. a failed try doesn't move the clock | five at once | 2 | No: all five are about the shape of `pretendWork`. The tests show it at a glance |
| 4. the log line after the wait | `runJobRan` | 1 | Yes, but every promise still holds: my proof spells out the world after each step, so a harmless change breaks it |
| 5. `pick` loses the jobs before the one taken | `pickLength`, `pickPerm` | 3 | Very well: "this statement is false", with two jobs, position 1, left 0, right 1 |
| 6. the budget one too strict | `budgetEnoughTree` | 1 | Yes: no `budget < used + job.duration` in the goal |
| 7. the log a second ahead | `simulateOrderedTree` | 3 | Very well: "expected `world.clock + 1 ≤ (world.note event).clock`" |

Break 2 passed the whole `check` with a clean bill. That is right, and a reminder that the statements are what counts.

## The addition: cancelling

`cancelled 30` in the file: the job isn't tried from that time on. Program: 10 lines more, 36 that differ. The first
check after the edit named **one** theorem as wrong, with a counterexample nobody had to think about:

    Note 1: this statement is false; a counterexample:
              job = { name = "", …, allowed = 0, priority = 0, arrival = 0, cancelled = Some 0 }
              left = 1

(a), (c), (d) and (f) needed no change. (e) and (g) had become false as stated, and had to be made narrower: "a job that
nobody cancels". That was the useful part: under one policy a job is done before its time and under another it isn't,
which a new test now shows. 2.5 minutes, 89 lines that differ in the proofs.

## What was good

- **The counterexamples.** Three times "this statement is false" came with the values: break 5, the addition and the first probe.
- **Induction on a program's tree** (`Effect.AlwaysTree`, `match reify`) from the guide worked, five times, with one small repair.
- **Errors keep going**: with one proof broken, the others are still checked and the tests still run, each marked with
  what it assumes. (Finding 1 is the price.)
- **Failing tests**: left, right, the first difference with its path, and for `all` the first item it fails for.
- **`W-ARRAY-COPY`** and the "a `|` inside an arm is between patterns for one value" note each told me what to write.
- **Speed of the loop**: about 3 s from an edit in a proof to the goals. `lint --fix` cleaned 34 hints in one go.
- **Names with accents and symbols** needed nothing: `été ☕` is read, sorted and printed.

## Not done

A job that needs another job (I chose cancelling). Pauses and priority aren't proved. The printing handler is tried by hand
only. The JavaScript module was run with `run --js`, not loaded from a page.
