# SW-9394: trial 23, `tiny`, a small language with its proofs

2 January 2027, compiler at 90a66be8e8. Written from the guide, `docs/syntax.md`, `stitchwort doc`
and `search` alone; the library's source and the board were opened only after the proofs were done.
Project: [SW-9394-tiny](SW-9394-tiny). Programs behind the findings: [SW-9394-probes](SW-9394-probes).
"Measured" means timed or counted here; "judged" is opinion. The machine was busy (load 9 to 22), so
short times are rough.

## Verdict (judged)

I would use it for this kind of program: a parser, a checker, a compiler, where the mistakes are quiet
and a proof says more than tests do. All five claims are proved, (c) and (a) for whole programs as
well, in about 20 minutes of work on proofs. One deliberate mistake (`x * 0` folded to `0`) passed
every test I had written and was caught only by the proof, which named the case.

What would make me hesitate:

- **The proof of the parser is the expensive part.** Reading back what was printed took 926 lines of
  proof of 1,880, more than the compiler's correctness. The lexer the guide recommends has no law.
- **JavaScript is much weaker than native at parsing:** about 100 times slower on a long program, and
  square in the depth of nesting, in time and memory.
- No wrong answer was found. Native, JavaScript, the machine and the reference evaluator agreed on
  everything they finished.

## What was proved

Statements are in `src/Tiny/Spec.sw`; no open goals, `audit` passes all 92 theorems, and the axioms are
none or `Quot.sound`.

| | Claim | Scope |
|---|---|---|
| a | The optimiser keeps an expression's value or error | expressions **the type checker accepts**; also whole programs |
| b | An expression's code pushes its value on any stack, or stops with its error | every expression |
| c | What the checker accepts never meets a wrong kind or an unset variable | expressions; also whole programs |
| d | The text an expression is printed as is read back as it | every expression whose variables have names that can be written |
| e | A program's code does what the program does | whole programs, `while` and nesting included |

Where these are smaller than the brief's wording:

- **(a) isn't for every expression.** With `x + 0 → x` in the optimiser it is false of them: where `x`
  is a boolean, the first is an error and the second isn't. So it assumes the checker accepted.
- **(d)** has the condition on names because `Var "if"` prints as a reserved word.
- **(e)** says nothing where the interpreter ran out of turns. Loops: `Stmt.run` takes a bound on
  turns, and running out is a result of its own (`TooManyTurns`), not an answer. I chose that over
  `Partial` because the theorems have to talk about the run.
- (d) is for expressions; that a printed *program* is read back is only tested.

## Times (measured, from `date` at each step)

| Step | From | Minutes |
|---|---|---|
| Reading the guide, first draft of the whole program | 03:18:33 | 3 |
| Program running: 2 checks, 7 errors, then clean | 03:21 | 3 |
| (c) for expressions | 03:24:27 | 1 |
| (a) for expressions, and (b) for a sub-expression | 03:25:24 | 1 |
| (b) at the top, and (e) with `while` | 03:26:19 | 1 |
| (d) for tokens: search, then proof | 03:27:08 | 6 |
| (d) for text: the lexer | 03:33:04 | 8 |
| (c) and (a) for whole programs | 03:40:48 | 3 |
| Runners compared, odd programs, `eval` | 03:44:00 | 11 |
| Five breaks | 03:54:44 | 1.5 |
| `%` added | 03:56:10 | 1 |
| Shrinking findings, lint, the board | 03:57:21 | 4 |

About 43 minutes in all, 20 of them on proofs. The Mac didn't sleep.

Checking (measured): the whole project from nothing but the library's cache 5.9 s, after an edit to
`Spec.sw` 0.4 s, unchanged 0.1 s. Building the executable 3.2 s. Checks over 10 s:

| Seconds | What | The proof was |
|---|---|---|
| 75 to 79 | `bracketsRun`, a continuation written inline (finding 4) | wrong |
| 13 | `bracketsRun`, an append bracketed the other way | wrong |
| 10 | (d) nearly done: one lemma wrong, one goal open | wrong in a lemma, right at the top |
| 10 | break 4, the checker forgetting `MaybeUnset` | wrong |

## Sizes (measured, lines after `stitchwort fmt`, blanks and comments included)

| Program | Tests | Spec | Proofs |
|---|---|---|---|
| 693 | 99 | 88 | 1,880 |

Proofs by file: the lexer 554, the parser 372, the compiler 341, programs (checker) 315, the optimiser
116 + 124, the checker 58.

## Running (measured)

| | native | JavaScript (`run --js`) |
|---|---|---|
| `print 1` | 0.01 s | 0.58 s (the compiler and Node starting) |
| primes below 2,000, interpreter | 0.023 s | 0.65 s |
| primes below 2,000, stack machine | 0.037 s | 0.52 s |
| primes below 30,000, interpreter | 0.65 s | 1.60 s (1.0 s without the start) |
| primes below 30,000, stack machine | 1.09 s | 1.45 s (0.8 s without the start) |
| parse 10,000 lines of `x = x + 1` | 0.10 s | 10.6 s |

So JavaScript runs the loop at about native's speed, and it is parsing that is slow there. The
reference evaluator takes 4.6 s for the primes below 2,000.

Agreement: division and every operator at 2^31, 2^53, 2^62, 2^63, 2^64 and their neighbours; a number
of about 14,000 digits; a literal of 50,000 digits; 100,000 brackets, `+`s, statements and nested `if`s
(native only, all right, at most 788 MB). 300 random programs agreed between the interpreter, the stack
machine, without the optimiser, and after printing and reading back; every tenth also under `--js`,
`--machine` and `--reference`. 235 of them stop at a division by zero, and none for any other reason,
as (c) says. Native took over 30 s on three of the 100,000-deep programs with the stack machine; that
is my compiler, which joins lists from the left.

## Findings, heaviest first

**1. Slow: nested brackets in JavaScript take time and memory that grow with the square of the depth.**
`deep-brackets-js.sw`. A `Parse.oneOf` inside a `Parse.oneOf`, in a `Parse.recursive`: depth 500 takes
0.7 s and 227 MB, 1,000 takes 2.1 s and 646 MB, 1,500 takes 4.5 s and 1,342 MB. Native reads 100,000 in
0.4 s. In `tiny` itself, `(x + (x + …` 1,000 deep took 25 s and 4.4 GB, and 2,000 deep ended in
`E-RESOURCE … JS heap out of memory`. With one `oneOf` it is linear, so it is the nesting of choices
that costs. Cost me 5 minutes. Not on the board (SW-9391 is about one long text, not depth).

**2. Wrong (a right thing refused): `eval` can't show a map with one entry.** `eval-a-map.sw`. After
nine `insert`s of the same key into a map, `stitchwort eval` says

    [E-RESOURCE] Error: ran out of resources: a value was too large to write out (over 2,000,000 parts)
    Note: this isn't a type error or a failed test: there's no answer within the limits

The map has one entry. After four it prints `{ vars = Map.fromList [("x", 8)], printed = [] }`,
and after seventeen `….vars.toList` prints `[("x", 65536)]` at once. My guess is that it writes out the
evidence the map carries, which grows with each insert. It is the first thing one tries on an
interpreter: `eval` of its final state. Cost 2 minutes. Not on the board.

**3. Missing: `Parse.lexer` has no law.** `lexer-has-no-law.sw`. The guide recommends it and `doc` says
"Theorems: none mention it". `Parse.locatedToEnd` has one (`runsLocatedToEnd`), but switching to it made
my error messages worse: each token swallows the blanks after it, so `got 'print'` became `got 'print '`
and the column at the end of the input moved. So I kept `lexer` and proved its law myself, about 160
lines (`roundsRun`, `lexerRuns`, `scanRuns`), which belong in the library. `Parse.runsMany` doesn't
serve, as a token's value holds its offset. SW-3983 asks for part of this (a `many` for values that
depend on the state); `lexer` isn't named there.

**4. Slow and misleading: a wrong step in a parser proof took 79 s to refuse, and the message blamed
the line before it.** `slow-refusal.sw.txt`. The progress notes were honest ("still checking … trying
other ways after one failed at …") and gave the line, which is the wrong one. I found the cause only by
pulling the step out into a lemma, where the message was short and right. Smaller copies are refused in
2 s, so I have no small program for it. Cost 2 minutes.

**5. Misleading: a call written inline isn't the same as one named by a `let`.**
`inline-call-differs.sw`. `Lit (Number (-item().toInt))` and `let n := item()` then
`Lit (Number (-n.toInt))` do the same, but neither `byComputing` nor a hypothesis about one proves the
other. `item() + 1` is accepted, so I thought the forms were interchangeable. The message prints both
without saying that the place of the call is what differs. This was the mistake behind finding 4.

**6. Missing: `cases` stops in a finite case split that it has the facts for.** `cases-loses-a-split.sw`.
Two records with a two-valued field: it reports the case `kind✝ = Numbers` while the goal still shows
`{ kind = kind✝, … } = { kind = Numbers, … }`. Writing the two arms by hand and `cases` in each passes.
Cost 1 minute. Not on the board as far as I found; SW-1264 is near it.

**7. Misleading: a variable named `at` breaks inside `rewrite`.** `at-as-a-name.sw`.
`rewrite same, Map.getInsert m at 1` says "`rewrite` found no `name` in the type of the term after
`at`". `at` is a fine name everywhere else. SW-6743 and SW-6762 improved this message, and this form
isn't reached by them.

**8. Misleading: `run` and `check` on a file of the project you are in.**
`stitchwort run src/Tiny/Main.sw` says "there's no namespace `Tiny`", though `eval` and `test` given a
file of the same project find it. It wants `run Tiny.Cli.main`; the message could say so. 1 minute.

**9. Smaller.**
- No library lemma splits `xs.map f = ys ++ zs`; I proved it (`mapSplit`), and it belongs in `List`.
- `(xs ++ [y, ..ys]).get xs.length = Some y` is there, but as `Std.Bytes.getAfterLength`.
- `stitchwort doc Parse.lexer` ends with a warning about a *search* that I didn't make ("was searched as
  a pattern … quote it").
- An or-pattern can't cover several columns (`| Plus, e, Lit 0 | Plus, Lit 0, e`): known, SW-5148.
- In `tokenClear`, `fmt` leaves the `|` of a long or-pattern at the ends of its lines, unlike every
  other arm.

## What was good (judged)

- **Totality cost nothing.** `Stmt.run` recurses on the turns and the statement together, across two
  functions and a nested list, and was accepted with no annotation. So were the proofs by that recursion.
- **`?` and the goals.** I wrote every proof as a skeleton with `?` and filled it from what was shown.
  The hypotheses "as written" and "computes to" together are just what is needed.
- **Speed.** Most checks were under 4 s, so guessing was cheap.
- **Laws of the parser library.** `runsRecursive` and `runsOperators` gave precedence and nesting
  without opening the parser: the operators' part is about 100 lines.
- **Messages that know other languages:** `by` and `Left` were each answered with the Stitchwort way
  (`InRight` wasn't). `E-NONEXHAUSTIVE` lists every place a new constructor is missing.
- **Failing tests** show where two trees first differ
  (`.Ok.value[3].Print.value.Bin.left.Bin.left: … Bin and Lit`).

## Five breaks

| Break | Tests | Proofs | Did the message lead there? |
|---|---|---|---|
| Operands of `-` swapped in the compiler | 3 fail | (b) | Partly: the right theorem and arm, but it says `(Bin op l r).compile` isn't the expected code, not that `-` is the case |
| `or`'s jump one too far | 1 fails | (b) | Yes: `r.compile.length + 1` here, but `r.compile.length` is expected |
| `x * 0` folded to `0` | **none** | (a) | Yes: `simplify Times (Var name) (Lit (Number n))` isn't equal to the original, "in the case where `l` is `Var`, `op` is `Times`" |
| Checker forgets "may be unset" | 1 fails | (c) | Yes: no arm matches `Some { sure = False, .. }`, the case that used to be impossible |
| Printer leaves out brackets on the right | 1 fails | (d) | Yes: found `r.tokensIn False`, expected `r.tokensIn True` |

For the swap and the jump the proof fails because it repeats the code's shape, not because it found the
behaviour wrong; a right change to the compiler would fail in the same way.

## Adding `%`

71 seconds from the first edit to everything passing.

| | Lines added | Lines changed |
|---|---|---|
| Program (syntax, meaning, checker, printer, parser) | 2 | 4 |
| Tests | 6 | 0 |
| Proofs about the parser and lexer | 13 | 14 |
| Proofs about the optimiser, checker and compiler | 0 | 0 |

The checker listed every `match` without the new case. The one place it can't know, the parser's table
of operators, was caught by the proof of (d): `operatorFrom "%"` gives `None`. The lexer's proof needed
the most edits because mine spells out the list of symbols once per symbol.

## Not done

- No proof that a printed program, rather than an expression, is read back.
- The optimiser doesn't drop what follows a `while true`.
- `eval` was tried on six expressions of `tiny`, not on the random programs.
- JavaScript wasn't run on nesting over 2,000 or programs over 10,000 lines, for its memory.
- I didn't look for the cause of finding 1, 2 or 4 in the compiler.
