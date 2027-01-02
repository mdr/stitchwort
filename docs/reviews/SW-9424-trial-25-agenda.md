# Trial 25: an agenda with repeating events (SW-9424)

2 January 2027, Opus, as a programmer who knows Haskell and has only the guide,
`syntax.md`, `doc`, `search` and the compiler's messages. The program is in
[SW-9424-agenda](SW-9424-agenda), the small programs behind the findings in
[SW-9424-probes](SW-9424-probes).

The program has since been shortened by the laws of SW-9432, by 129 lines:
`OrderProofs.sw` is gone (its laws are in the library), and the reader uses
`Text.words` again. What follows, sizes included, describes it as it was.

## Verdict

**I would use it for a program like this one.** The program worked at its
first run, every run on every route gave the right answer, and all of (a) to
(h) is proved, in about 15 minutes. The best part is how quickly a mistake
comes back: most checks took one or two seconds, and the message usually
named the fix.

**What would make me hesitate:** three times a right step was refused because
of something beside it, not because of the step (findings 1 and 2), and each
time the message pointed elsewhere. I got past them by luck and habit: move
the fact into its own lemma. A newcomer would conclude that the fact was
false. Second, a date's text in a goal makes ordinary steps take seconds and
messages fill pages (findings 3 and 4). No wrong answer or crash was found.

## Times

Measured with `date`; 38 minutes of the 80, from the start of reading. The Mac
did not sleep.

| Step | From | To | Minutes |
|---|---|---|---|
| Read the guide | 08:35 | 08:37 | 2 |
| Write the program and tests (before the build was done) | 08:37 | 08:42 | 5 |
| First check, tests, samples, the large file | 08:43 | 08:45 | 2 |
| (a) to (d), intervals | 08:45 | 08:47 | 2 |
| (e) to (g), daily and weekly | 08:47 | 08:51 | 4 |
| (h), printed and read back | 08:52 | 09:01 | 9 |
| A slow proof made quick, comparisons, a fault of mine mended | 09:01 | 09:08 | 7 |
| Six breaks, then the addition (events over midnight) | 09:08 | 09:10 | 2 |
| Probes narrowed, library and board read | 09:10 | 09:13 | 3 |

## Sizes

Lines, after `stitchwort fmt`, with the addition.

| Part | Lines |
|---|---|
| Program (`Interval`, `Rule`, `Event`, `Format`, `Main`) | 479 |
| Tests (25) | 141 |
| Statements (`Spec/Spec.sw`, `Spec/Meaning.sw`) | 168 |
| Proofs: intervals (a) to (d), dates (e) to (g), format (h) | 160 + 292 + 315 |

## The program

`next` uses a bounded search, not a stream: a stream can't say that a date
never comes. Months repeat after 400 years, so 4,800 periods without a date
settle it. This argument is in a comment and isn't proved.

Speed, 1,000 events over 2026 to 2035 (measured; each once; building takes 1.6 s):

| Question | Lines out | Built executable | `run` | `run --js` |
|---|---|---|---|---|
| `show` | 98,042 | 0.36 s | 0.8 to 1.7 s | about 1 s, 334 MB |
| `clashes` | 59,537 | 0.36 s | 0.74 s | about 1 s, 340 MB |
| `next` | 1 | 0.03 s | 0.42 s | about 1 s, 263 MB |
| `free` | 1 | 0.03 s | 0.42 s | about 1 s, 259 MB |

**Looking for wrong answers.** An independent program in Python, which tests
every day, agreed with `show` on the large file, both samples and 60 random
files (dates from 1900 to 2100, empty files, zero-length events, equal starts,
ranges back to front). Native, `--js`, `--reference` and `--machine` agreed on
17 questions about the two samples and two odd files: titles outside the basic
plane, numbers over 2^64, a rule that never happens, a date in the year 1,
ranges of centuries. Native and JavaScript agreed on three more, one over the
years 1 to 9999. `stitchwort eval` agreed on 158 lines of the odd sample.

**A fault of mine, found here:** `99999999999999999999999 times` made `show`
run for ever, since the last date was found by counting. It now stops after
the year 9999. The language's totality doesn't help: the count is a number
that gets smaller, so the function is accepted.

## What is proved

All in `Spec/Spec.sw`, with `check --strict` and `audit` clean.

- (a) `overlapSymmetric`, `overlapSharesMinute`; (b) `mergeKeepsMinutes`;
  (c) `mergedIsApart`, which also says that merged intervals don't touch;
  (d) `busyOrFree`, and `freeListsGaps`, that `agenda free` lists those.
- (e), (f) `dailyDates`, one `↔` for both directions, and `dailyRises`.
  (g) `weeklyDates`, also both directions, and `weeklyRises`.
- (h) `readsBack`, for an event that fits `EventFits`: title without spaces
  round it and without `|`, years 1 to 9999, no step of 0, and so on.

**What these don't say.** Nothing is proved of monthly rules, of `next`, or of
endings and dates left out: tests cover those. The specification shares
`periodOf` (which week a date is in) with the generator. (h) is about one
line: a title that starts with `#` prints as a comment in a whole file.

**I changed the program for a proof once:** `Text.words` has no theorem, so the
reader now uses `split ' '` without the empty pieces. A tab no longer
separates words.

## Findings, heaviest first

### 1. Wrong: `rewrite` refuses a fact because a `let` names it

`rewrite-by-a-let-named-fact.sw`. The goal is `f xs.toNonEmpty.toList = "a"`.
`rewrite List.toNonEmptyToList xs` passes, and so does the same fact as a
parameter. After `let whole := List.toNonEmptyToList xs`, `rewrite whole` is
refused, also with the `let`'s type written:

```
[E-REWRITE-NOTHING] Error: `rewrite` found no `xs.toNonEmpty.toList` in the goal
 Note 1: goal: `f xs.toNonEmpty.toList = "a"`
 Note 2: the goal has `xs.toNonEmpty.toList`, which computes to the rule's left side, but the goal
   as it computes has gone past it, so the search can't see it: state the step as a chain …
```

With `at` a hypothesis there is no Note 2. Cost: 1 minute. Not on the board as
such; SW-9422 (one design for `rewrite`'s late searches) is the same family.

### 2. Wrong: `arithmetic` forgets what `toNat` is when a date or a `let` is near

`arithmetic-toNat-beside-let.sw`.

```
theorem alone ∀ (a b c: Int) (h: a ≤ b): (a - c).toNat ≤ (b - c).toNat := arithmetic      -- passes
theorem besideDates ∀ (a b c: Int) (h: a ≤ b) (x y: Date) (order: x ≤ y):
    (a - c).toNat ≤ (b - c).toNat := arithmetic                                           -- refused
```

It is refused too after `let size := (b - c).toNat`. The message gives a model
with `a = b` and two different `toNat`s, and says that "no fact connects them".
Cost: about 2 minutes, as the same line passed in every
small file I tried. Moving four facts into lemmas on plain `Int`s was the way
round. Not on the board. SW-8172 taught `arithmetic` about `toNat` and SW-8311
about dates. Judged from the source, not tried: what is known of `toNat` is
used in a further try, and an earlier further try may use up what is allowed.

### 3. Slow: `cases` builds a term of ten million nodes behind a date's text

`cases-builds-a-huge-term.sw`. That a field with two dates isn't
`[number, "times"]`: 6.6 s, over half in the kernel, 10,084,702 nodes. The same
over two variables, then applied to the dates' texts: 3 ms. The proof is right
both times. It was 8 s of a 26 s check, and only `--timings` showed where.
Cost: 2 minutes. Not on the board.

### 4. Slow and misleading: steps near a date's text

- **A wrong step, 45 s to refuse.** An arm `_ => True` in a `Prop` turned the
  whole `match` into a `Bool`, and the fact from it was refused with the
  calendar's formula written out over pages. `true-arm-makes-a-bool.sw` shows
  it in 2 s: `expected: 1 ≤ last.year ∧ last.year ≤ 9999`, `found:
  ((Std.Int.decLessEq 1 (if … / 153 ≤ 9 then …`. The cure, `Unit` for `True`,
  isn't mentioned; a word at the arm would have saved it. `.read` is offered,
  and works. If the match is a definition of its own, the fact passes as it is.
- **A wrong step, 44 s to refuse.** `rewrite … at day` where `day` doesn't have
  the term. `rewrite-finds-nothing-slowly.sw`: 542 ms, against 1.6 ms with a
  variable for the date's text.
- **`E-REWRITE-BUDGET`** on `rewrite Result.traverseCons` over dates, a right
  step, with pages of formula. The whole check took up to 45 s (not timed alone).

Cost: 4 minutes together. That some wrong steps are slow is known (SW-9419,
SW-9426, SW-9393); that a date's text sets it off isn't on the board.

### 5. Misleading: a wrong name after a generated equation

`equation-name-gone.sw`. After I added an `if`, `timeOf.eq1.continues.continues.ifFalse.ifFalse`
was gone, and the message was:

```
[E-UNKNOWN-FIELD] Error: `Function` has no field or function `continues`
 Note: it is a proof for every `from`: to use `.continues` on what it gives, apply it first, …
```

The advice can't work. Where no `eq1` exists, the message is right: "no such
equation", with the list. Cost: under a minute. Not on the board.

### 6. Missing: `arithmetic` on an equation between two tests

`arithmetic-on-bool-tests.sw`. `(a <= c && c < b) = False` passes, but
`False = (a <= c && c < b)` and `(test) = (other test)` are "unsupported
structure", while the note lists `&&` and `… = False`. `cases` proves both; the
message doesn't say so. Cost: 1 minute, twice. Not on the board.

### 7. Misleading, small: an internal name for the order on dates

`internal-name-in-goal.sw`. Goals and mismatches show
`Date.%compare first date ≠ Greater` for `first ≤ date`. Break 3 below is told
in these words. SW-5311 and SW-5730 are about the same name.

### 8. Missing from the library

No theorem about `Text.words`; what characters `Date.text` and `Nat.toText`
have (I proved that they have neither a space nor `|`); `List.sortOnSorted`;
`Nat.maxComm` and `Nat.minComm`; that `filter`, `filterMap` and `flatMap` keep
`List.Pairwise`; that `List.stepRange` rises. The last two are proved in
`OrderProofs.sw`, in general form, ready to move.

One missing import of `Monday` and the others gave 21 errors, one a use. The
guide says that there are no property tests, so I wrote a generator.

Checks over 10 s: two with a wrong step (45 s and 44 s), the one with
`E-REWRITE-BUDGET`, three unfinished ones with smaller mistakes (15 to 16 s),
and the right ones while finding 3 was in them (24 to 26 s).
The whole project, without its own cache, now takes 14 s. Three right proofs
over the printed line take 1.5 to 3.2 s each.

## What was good

- **Generated equations of a function** did the hardest part of (h).
  `repetitionOf.eq2.continues.alt1.continues.continues` is the lemma I had
  started to write by hand, with its conditions as premises. I found them late,
  with `doc`; no message had named them.
- **Messages with the fix in them:** "`h` settles the `if` … write `cases`
  here", "this is a test fact: add `.read`", the field that two constructors
  share, the unreachable arm to delete.
- **Open goals**: writing `?` and reading what is left was my whole way of
  working. Counterexamples on an open goal stopped two false statements.
- **The library**: `Date` with laws, `Text.splitJoin`, and `List.stepRange` with
  a membership law that holds for a step of 0.

## Six breaks

One at a time, each put back. The sixth is there because a proof noticed each of
the first five.

| Break | Proof that notices | Tests | Does the message lead there? |
|---|---|---|---|
| `<=` for `<` in `overlaps` | `overlapMinute` | 2 of 24 | Half: "expected `… < …`, but this has type `a.overlaps b`", without the `<=` |
| Touching intervals not merged | `mergeFromCovers`, `mergeFromApart` | 1 | Yes: "expected `next.start ≤ one.stop`, but … `next.start < one.stop`" |
| Last day of a range left out | `datesMean` | 5 | Yes, in the words of finding 7 |
| Weeks start on Sunday | `dayOfWeekWeek` and 2 more | 2, random ones only | Yes: a formula with 4 beside one with 3 |
| Printer writes `week` for `weeks` | `ruleBack` (10 s) | 1 | Yes: the goal has become the reader's own error text |
| `next` leaves out the `until` date | none: nothing is proved of `next` | 1, a random one | The test says which seed |

## The addition: events that last over midnight

`1320 to 1800` is 22:00 to 06:00 the next day. Under 1 minute. It changed 46
lines: 25 of program (`clashes` now looks into the next day, and `free` at the
day before), 8 of tests, and 13 of statements and proofs. The interval and date proofs
needed nothing. Two proofs noticed: `timeBack`, for the new check in the reader,
and `freeListsGaps`, whose statement took only one day's events and so was no
longer true. That was the more useful one. `afterMidnightHolds` is new: what an
event takes of the next day is what it holds a day later.

## Not done

Nothing proved of monthly rules, `next`, endings or a whole file. `eval` was
compared on one question only. No timing was repeated enough to give a spread.
