# Trial 24: `patch`, a diff, patch and merge tool (SW-9413)

2 January 2027, compiler `4c4f8df75b`. Written by an agent (Claude Opus 5.6)
in the part of a functional programmer new to Stitchwort, from the guide,
`docs/syntax.md`, `--help`, `doc`, `search` and the messages; the source and
the board were read only afterwards. The program is in `SW-9413-patch`, the
small programs behind the findings in `SW-9413-probes`.

## Verdict

Yes, I would use it for this. All of (a) to (g) are proved with no hole or
assumption, and so is the tool as a whole: for any two texts, what `diff`
prints, applied to the old one, gives the new one, and applied in reverse gives
the old one. I did not expect to get that far. The checker answers in about a
second, and a false statement is met with a counterexample.

I found no wrong answer of a running program: all runners agreed wherever I
compared them. The heaviest finding is a true `rewrite` step refused.

What would make me hesitate:

- A file can't be read from a pipe, so `patch diff <(a) <(b)` doesn't work.
- There are no property tests. I wrote my own generator, without shrinking.
- The simple table takes memory in proportion to old × new: about 230 to 460 MB
  for 2,000 realistic lines. That is my algorithm's fault, not the language's.

## What was made

`diff [--ignore-blanks]`, `apply [--reverse]` and `merge`, with exit statuses
0, 1 and 2. A text is its pieces between newlines, so a missing last newline and
`\r\n` need no special case.

| Part | Before the addition | After |
|---|---|---|
| Program | 430 lines | 448 |
| Statements and proofs | 779 | 880 |
| Tests | 101 | 116 |

Formatted lines, comments included. The theorems to read are in `Spec/Spec.sw`.
`audit`: 80 theorems and 7 generated lemmas, none failed.

| Statement | State |
|---|---|
| (a), (b) edits give new from old, and reversed the other way | proved, any type with equality |
| (c), (e) the kept items are a common subsequence, and none is longer | proved |
| (d) the table agrees with the plain recursion | proved, as the same script |
| (f) a printed patch is read back | proved, if no line holds a newline; proved that `diff`'s never do |
| (g) merge with one side unchanged | proved, both sides |
| more: hunks, then whole texts, there and back; the addition | proved |

Not proved: what a merge with changes on both sides should mean, that hunks
show three lines of context, and the exit statuses. These are tested, except
that the conflict markers were not until break 7.

## Times

| Clock | State |
|---|---|
| 06:12:59 | build done; guide read and everything drafted meanwhile |
| 06:16:48 | (a) to (e) and (g) proved, 18 tests pass |
| 06:20:56 | (f) and the whole tool proved |
| 06:27:43 | samples, timings, comparisons, seven breaks |
| 06:29:46 | the addition, proved |
| 06:39 | probes, and the cause of finding 1 narrowed down |

Measured with one worker on a busy Mac (load 34 to 67 at 06:35), so wall times
are pessimistic:

| Run | Time |
|---|---|
| check of the whole project, library cached | 2.3 s |
| check after an edit | 0.3 to 1.6 s |
| slowest check of a proof, right or wrong | under 2 s; none over 10 s |
| first `search` and its index | about 80 s |
| build of the executable, once warm | 1.0 s; `--optimize` 1.3 s |

A diff of 2,000 lines, ranges over three runs. The JavaScript times include the
compiler's start, its cached check and Node's start:

| Files | Native, wall | Native, CPU | Native, memory | JavaScript, wall | JavaScript, CPU |
|---|---|---|---|---|---|
| a tenth of the lines changed | 1.4 to 1.6 s | 0.9 s | 232 MB | 1.9 to 2.2 s | 1.6 s |
| every line changed | 1.9 to 2.2 s | 1.3 s | 458 MB | 1.8 to 2.1 s | 2.1 s |
| lines from three values | 1.3 to 1.6 s | 1.0 s | 21 MB | 1.3 to 1.6 s | 1.3 s |

- Native code is little faster than JavaScript here, and `--optimize` changed
  little (one run each: 1.39 s against 1.43 s).
- A patch of 10,000 hunks on 100,000 lines: 1.7 s native, 8.4 s JavaScript. My
  `applyFrom` measures the rest of the file at every hunk, which is quadratic.
- A million lines against a one-line file: 1.8 s and 1.4 GB native, 8.9 s in
  JavaScript. No stack ran out, though nothing was written with that in mind.

## Findings, heaviest first

"Known" comes from a search of the board's titles, so "not found" is weak.

### 1. `rewrite` refuses a rule that is there, behind two names (wrong)

`BehindAName.sw`. With `pieces text := text.splitList '\n'` and
`joined texts := Text.join texts '\n'`, the library's `Text.splitListJoin`
rewrites `(pieces (joined texts)).length` for a variable `texts`, and for
`(table old new).items.map .trimEnd`. With `table (pieces old) new` in the same
place it is refused:

```
[E-REWRITE-NOTHING] Error: `rewrite` found no `(Text.join ((table (pieces old) new).items.map Text.trimEnd) '\n').splitList '\n'` in the goal
 Note 2: goal: `(pieces (joined ((table (pieces old) new).items.map Text.trimEnd))).length = …`
 Note 3: the search compares what terms compute to: it looked for `[MkText (Text.splitChars …).fst, ..…]`, … in what the goal computes to
```

The step is right: the same statement follows from the variable's theorem by
`ofAny _ good` in the same file. It happens when the argument itself computes
part of the way (`pieces old` computes to a list with a first item). A `table`
that returns the list rather than a record passes. The cause isn't known to me.
No note says what to do, which is to state the equation as a lemma of its own. Cost: one minute in the trial, since
I guessed that. Not found on the board; SW-9266 (done) is a relative.

### 2. `if x = x` over a type with `DecEq` is not closed by anything (missing)

`RefuteRefl.sw`. For `same x y := if x = y then True else False`, the statement
`same x x = True` is refused by `cases`, `byComputing` and `byFacts`, and
`same x y = True` with `equal: x = y` in scope is refused by `cases`:

```
[E-CASES] Error: `cases` couldn't close the case it reached by the splits (x == x) = False
 Note 1: goal: False = True
```

`rewrite DecEq.refl x` proves it. No message names that lemma, and it is in
neither the guide, `syntax.md` nor the proving guide. `search` found it from
`[auto eq: DecEq ?a] → (x: ?a) → (x == x) = True`. Every proof about a program
that compares items of any type meets this. Cost: about two minutes. Not found;
SW-5999 (done) made related lemmas.

### 3. A file that is a pipe can't be read (missing)

`ReadPipe.sw`. `patch diff <(sort a) <(sort b)` and `/dev/stdin` give
`/dev/fd/11: not a regular file, so it isn't read`, on every runner. For a tool
in the family of `diff` this is everyday use. The source shows that it is on
purpose; the guide and `syntax.md` don't mention it, and nor does
`doc Std.Files.read`. Not found on the board.

### 4. A variable called `at` in a rule is read as the keyword (misleading)

`NamedAt.sw.txt`. `rewrite Nat.addZero at more`, with `at` a variable:

```
[E-REWRITE-RULE] Error: this equation's left side starts with an unknown function
 … there is no function or constructor of its left side to look for in the type of `more`
 Note: the rule's explicit argument `n` is left off, …: write it after the rule, such as `rule value`
```

The note asks for what was written. The same slip with `Nat.addComm` gets a
very good note ("`at` is the rewrite keyword…"), which SW-6762 (done) added. In
my program it was "this isn't a function". Cost: one minute.

### 5. An inner `match` on one line takes the outer's next case (misleading)

`NestedMatch.sw.txt`, in a `match induct`:

```
[E-PARSE] Error: expected `=>`, but found `x`
 12 │     | eq2 x rest ih => arithmetic
```

With two scrutinees the message explains it perfectly ("an arm belongs to the
nearest `match` before it…"). Cost: one minute. SW-9359 (done) is a relative.

### 6. `_` is solved from the facts before the goal (misleading)

`PickedFromFacts.sw`. In `betterOf p _ _ one two` the goal settles both `_`,
but they are taken from the types of `one` and `two`, which only compute to what
is needed: ``expected `((a.skip x).better (b.skip y)).kept = 0`, but this has
type `(a.better b).kept = 0` ``. Writing the two arguments mends it. The message
doesn't say that a `_` was solved, nor from what. Cost: two minutes.

### 7. Shown values differ from place to place (small, misleading)

- `ShowTuple.sw`: `"${(1, "a", 2)}"` is `(1, ("a", 2))`, where the source and
  `eval` write `(1, "a", 2)`.
- `ShowHidden.sw`: a failed test writes `"a\u{200B}"`, but `Show.toSource`, and
  so `"${["a\u{200B}"]}"`, leaves the character as it is, so two texts that
  differ can look equal. `\r` is escaped. My own message "should be 'a', but it
  is 'a'" was this kind of mistake; `toSource` mended it only for `\r`.

### 8. Names a newcomer tries (small, missing)

`Names.sw`. `xs.at 0`, `same.symm` and `text.toSource` get "has no field or
function" and no suggestion, where the names are `xs.get`, `.flipped` and
`Show.toSource`. `Eq.sym` is answered very well ("…swap with `h.flipped`").
`xs.get? 0` reads the `?` as a hole: "it's applied to an argument, but its type
is `Option Nat`".

## Looking for wrong answers: all agreed, by checksum of the output

| What | Runners |
|---|---|
| `diff` of 8 odd pairs (empty, only newlines, `\r\n`, U+2028, NUL, joined emoji, byte order mark, 500 random non-BMP lines) | native, machine, JavaScript, reference |
| 11 patches and merges, most malformed, with their messages and statuses | native, JavaScript, reference |
| 2,000-line pairs, a 2-million-character line | native, optimised, JavaScript; reference for one pair |
| 10,000 hunks; a hunk of 300,000 lines; files of a million lines | native, JavaScript |
| `Odd.sw`: 400 pairs of odd texts, diff, merge and misfit | all four, and `eval` (same numbers) |
| `Stress.sw`: 3,000 random pairs there and back | all four |
| `Mangled.sw`: 2,000 patches with one character spoilt, and merges | all four; `eval` at its start |
| `TextOdd.sw`: trimming, case, splitting, sorting of odd characters | all four |

One sum from `Mangled.sw` was also proved by `byComputing`, so the checker
agrees with native code there. `byComputing` of a diff of 300 by 300 items is
fast: three theorems of up to that size, one false, took 5 s. Names of files
with blanks, emoji or a newline work, and a file that isn't UTF-8 is refused.

## Breaking it on purpose

One change at a time in a copy; each check took under 2 s.

| Break | Proofs | Tests failing | Does the message lead there? |
|---|---|---|---|
| 1. table: the cell below, not diagonally below | `rowAbovePlain` | 10 of 18 | Yes: `x = 0, xs = [], new = [0]`, both rows, first difference |
| 2. reverse: insert and delete not swapped | 3 lemmas, 8 errors | 3 | Partly: the two real ones come first, the rest are echoes |
| 3. a later hunk starts one too far | 3 lemmas | 5 | Yes: "`Succ oldAt` here, but `oldAt + 2` is expected" |
| 4. the worse of two scripts is taken | `betterOf`, `betterKeeps` | 6 | Yes: a counterexample with kept 0 and 1 |
| 5. merge: my change dropped for the base | `settleTheirs` | 2 | Yes: `mine = [0]`, "left: Settled [] right: Settled [0]" |
| 6. two lines of context, not three | `hunksTurn` | 2 | No: no stated theorem is false, the proof only quotes the old code |
| 7. conflict prints mine twice | none | none | Nothing noticed it |

Break 7 is the lesson: I had proved a great deal and neither proved nor tested
the one thing a user of `merge` reads. A test for it is in now. Break 4 is the
best case for proofs: my 400 random lists passed it, because they compare the
table with the plain recursion and both use `better`.

## The addition: `diff --ignore-blanks`

Edits are found between the trimmed lines and then put back over the lines
themselves (`Loose.sw`). It took about two minutes: 18 lines of program, 15 of
tests and 101 of statements and proofs. Nothing proved before had to change:
`hunksTurn`, `printedPatchReadsBack` and the lemmas on lines were used as they
were, because they are about any edits. The new theorem says what the option
means: the patch applies to `old`, and what it makes differs from `new` only in
blanks at line ends.

## What was good

- Counterexamples in the error of a failed lemma, with the first difference,
  and notes such as "this rule and what follows it aren't needed".
- `search` by the shape of a statement: `Text.splitListJoin`,
  `Text.splitListAbsent` and the `Parse.runs…` family were all there, and the
  header's parser was proved to read what is printed in nine lines.
- The test display: both sides, the first difference, which condition failed.
- Speed of checking. I never waited for a proof.
