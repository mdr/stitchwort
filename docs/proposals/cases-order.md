# What `cases` splits first

**Status:** built, 1 January 2027 (SW-9357, SW-8686). It adds no syntax. Steps
are evaluation steps as `check --timings=all` counts them, measured that day.

## In plain words

**The problem.** `cases` proves a goal by taking values apart until each case is
plain. With many facts in scope it took apart the values of all of them, also of
those that have nothing to do with the goal. Each such fact multiplies the cases
of the others, so the steps or the cases ran out before it came to the one fact
that the goal needed.

**The change.** Where the usual search takes long or runs out, `cases` stops for
a short *near try*. It splits what the goal itself waits for, and then only what
the facts about the goal's own variables wait for. And a case that says the
goal's own test is `True` now proves the goal.

**What it does.** A proof of a staff rota that was refused after 168 million
steps is accepted after 0.4 million. A theorem that took 225 million takes 11.
A `cases` that fails, or that takes long and closes as before, pays at most 3
million steps more, where each of its tries has 20 million. A declaration whose
body is checked more than once pays that more than once.

## How it chose before

In each case the search took the first value it found in this order:

1. what the goal is stuck on, except where that is the goal's own whole side:
   `f x = True`, or a comparison of numbers such as `0 < (note late).length`,
   which the search takes as one value;
2. what *each* fact in scope is stuck on, the latest fact first;
3. the goal's whole side from step 1;
4. what a fact with no constructor side waits for.

Nothing in step 2 asked whether the fact had to do with the goal. Each try had
20 million steps and 64 cases (256 for the one that takes the hypotheses first),
and one that failed was followed by others that made much the same splits.

Earlier repairs each added a try for one shape of it: a goal under binders
(SW-8601), what a program tests, whole (SW-8396), a look inside calls (SW-8870).

## What went wrong in three programs

| Program | What it split | What the goal needed |
|---|---|---|
| The rota's `skilled`, goal `shift.skill ∈ person.skills` | duties, people and texts, from the third case on | nothing more: that case says the goal's test is `True` |
| `noted`, goal `(note clash).length > 0` beside seven facts about tables | every table, in every combination | `clash`, which its step 3 put last |
| `linesGrow`, two parsed lines in scope | the later line's parser | the parser of the line that the goal is about |

The smallest programs are `examples/accept/cases-near-goal-first.sw` (the last
two) and `cases-known-test.sw` (the first).

## The rule

The near try chooses in this order:

1. a value that a running program in the goal tests, whole;
2. what the goal is stuck on;
3. what is stuck *inside* the goal's whole side: `late` in `(note late).length`;
4. what the facts that mention a variable of the goal are stuck on: those that
   mention most of its variables first, and the latest first among equals;
5. the goal's whole side;
6. what such facts wait for, with no constructor side.

Variables that are types don't count: every fact about lists of `a` mentions
`a`. A goal that mentions no variable, such as `Void`, follows every fact. The
goal is read again in each case, so what a split brings into it counts from then
on.

It is made where the first try has taken 2 million steps (`near::CUT`) or has run
out of cases, and it has 1 million (`near::STEPS`). It ends at the first case it
can't close. Where it fails, every try is made in full as if it had not been, so
what `cases` proved it still proves. What the first try closes in under 2 million
steps keeps its proof, term and hash.

The near try's failure is told where the error would say only that the cases or
the steps ran out: "what is left once only what the goal waits for is split …",
with the goal and its case.

**The known test** is a closer, and so in every try: the goal's decision
procedure is found as `auto` finds it, and where its test doesn't compute but a
fact or a case's equation says that it is `True`, the proof is `Decidable.sound`
of that fact.

## What it cost and saved

| Declaration | Before | After |
|---|---|---|
| `skilled` (rota) | 168.1 M, refused | 0.45 M |
| `linesGrow` (rota, its slow form) | 225.3 M | 10.8 M |
| `noted` beside seven tables | 52.4 M | 2.3 M |
| `noted`, small | 12.4 M | 0.8 M |
| `keptSame` | 0.80 M | 0.10 M |
| `known` | 0.99 M, refused | 0.02 M |
| `bookedTwoKeeps` (`sql-keeps-numbers.sw`) | 24.7 M | 8.3 M |
| a false version of `skilled` | 300.0 M, refused | 313.4 M, refused |
| the spreadsheet of trial 20, all its own declarations | 181.3 M | 80.6 M |
| the rota, all its own declarations | 155.3 M | 158.5 M |

`linesGrow` has four `cases`; the largest of its near tries took 0.5 million of
the 1 it may.

Over a fixed sample of 113 example programs (the 87 `cases*.sw` and 26 others that
use `cases`), no declaration that was accepted is refused. Of 1,139 declarations
66 moved, and the steps of all together went from 1,065 to 1,156 million, 8.6%
more. Nearly all of that is from proofs whose first try closes after more than 2
million steps: they pay the 2 million that are spent twice and up to 1 for the
near try. In proportion that is most for `clamped`, 4.8 to 7.7 million, and for the
small `commasFit`, 0.11 to 0.32; in steps for `otherFacts`, whose body is checked
three times, 31.9 to 40.6. That is the price of the rule, and the sample is the worst place for it: most of its programs were
written to take a `cases` to its limits.

One proof in the sample has another term: `bookedTwoKeeps`, with 3 generated
matches where it had 52. All the others keep their hashes.

## A false goal

*Added 2 January 2027 (SW-9370, SW-9371, SW-9374).*

A try goes on after its first open case, and others follow it, since one of them
may close what it left open. For a goal that is false none can. So at an open case
`cases` looks for small values of the variables at which every fact in scope holds
and the goal doesn't (`cases/refuted.rs`). If there are some, a proof would prove
something false, so no try can find one: the `cases` stops and reports that case.

- **What is checked.** The values must refute the goal that the `cases` was asked
  for, with the facts around it, and not only what is left of it in the case.
- **What says nothing.** No values found in 100,000 steps; a fact or a goal that
  isn't decided; a variable of a type that no value is made for, such as a
  proposition; a goal that is a function. Then every try is made, as before.
- **Where it looks.** At the first three cases that the first try leaves open, and
  the first of the near try. The later tries come to the same cases.

The alternative was to ask whether everything in the case is computed, so that no
try has anything to split. That is a special case: then any values will do. Of 18
false goals tried, values refute 13, and everything is computed in the first open
case of 3 (read off the cases, not built): most have a fact that is still stuck,
such as `shift.skill ∈ person.skills`.

| False goal | Before | After |
|---|---|---|
| `skilled` (rota), three false versions | 204.6, 170.0, 132.7 M | 2.3, 1.3, 1.8 M |
| `skilled`, fewer than four duties | 141.7 M | 144.2 M |
| the rota of trial 21: `roomLeft`, `isAway` | 294.5, 135.0 M | 2.8, 2.8 M |
| the same, `onlyOne` | 23.3 M | 23.9 M |
| `keptSame`, false | 3.02 M | 0.04 M |
| the spreadsheet of trial 20: `left.compare right = right.compare left` | 1.03 M | 0.07 M |
| `noted`, false, beside seven lists | 11.6 M | 10.9 M |
| the law of a clause that loops, `picksEach` | 144.0 M, refused | 2.4 M, accepted |

A `cases` that fails with no values found, or that closes after its first try left a
case open, pays for the looks: at most 0.7 million steps, where the first try was
cut short and made again. They are taken aside, and count towards no limit. Over
1,109 declarations of 115 example programs that use `cases` that is 0.2% more steps,
and every one keeps its hash.

**A try that repeats.** "Last, with the hypotheses' equations" makes the first
try's splits, and does otherwise only where a hypothesis says what a variable is or
a variable has a type with no values. Where the first try left a case open with no
such hypothesis on the way to it, the last one would leave it open too, and isn't
made.

**The law of a clause that loops.** What a program does next is any operation, so
`cases` split it until its cases ran out. Where the first try was cut short or ran
out, the near try now starts with the equation that `byComputing` uses there
(`moved_pure::for_cases`).

## What was not done

- **Near first, always.** It would be cheaper where facts are many, but every
  proof by `cases` would get another term, and a goal that needs a fact about
  other variables pays for both.
- **Only after the first try has run out.** No steps are then spent twice, but
  `linesGrow` keeps 60 of its 225 million.

## What is next

- **False goals whose values are large.** A rota of four duties at least eight
  hours apart, or a currency code of three capitals, isn't among the small values
  that are looked for ("A false goal" above), so those refusals are as slow as
  before.
- **A definition, or a group of mutual theorems,** gets no near try: one that
  succeeds can change what a later part sees, and only a declaration that can be
  checked again without it may have one.
