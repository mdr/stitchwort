# List comprehensions (SW-5084)

**Status:** proposal, 29 November 2026 (D3792). Nothing is built. A paper
note: no code was run; the Stitchwort examples in the new syntax are
sketches. Claims are marked **[measured]** (a command over the repo, given
in §1), **[read]** (read in the file named), **[verified]** (fetched from the
source in "Sources" today) or **[unverified]**.

Matt's question: "I know we have the Each ability, but I'm interested in
whether a list/collection comprehension syntax might still be useful for
Stitchwort as a more concise way of building lists."

## In short

- **The problem.** Building a list from two or more lists ("every position
  of the grid", "every pair on different lines") is written today as a
  `flatMap` holding a `map`, with a lambda and a closing bracket per level.
  `Each.collect` was meant to cover this and is used in one program.
- **The change.** A comprehension, read by the compiler as the same
  `flatMap`/`map`/`filterMap` calls a person writes by hand:

  ```
  -- now
  List.range 0 lab.height |> .flatMap (row => List.range 0 lab.width |> .map (column => ({ row, column }: Position)))
  -- proposed (spelling is D3794)
  [for row in 0 ..< lab.height, column in 0 ..< lab.width => ({ row, column }: Position)]
  ```

- **What it should do.** About 39 places in `aoc/` and `games/rogue`
  **[measured]** get shorter and lose their nesting (the ten in §3 lose about 20%
  of their characters **[measured]**); they run at `flatMap` speed, because they are
  `flatMap`; proofs use the list lemmas std already has, because the kernel
  sees nothing new. For the plain two-list shape the comprehension is the
  *same term* as today's code, so hashes and proofs don't move.
- **`Each` stays**, for what a comprehension can't do: searches that choose
  inside helper functions, give up early, or mix choice with other
  abilities. It stops being presented as "the comprehension".

## 1. The problem

What was counted, over `aoc/` and `games/` without the `Proofs/` folders
(23,117 lines of `.sw` **[measured]**, `find … | xargs cat | wc -l`):

| What | Count | How |
|---|---|---|
| Lines using `flatMap` | 103, in 58 files | `grep -E '\bflatMap\b'` **[measured]** |
| …with `.map`/`.filter`/`.filterMap` on the same line | 35 | `grep -E 'flatMap.*\.(map\|filter\|filterMap)\b'` **[measured]** |
| …of those, a list nested in a list's `flatMap` | 27 | read one by one **[read]**: 3 are chains, not nests (2024 Day23:89, 2020 Day09:83, 2020 Day16:93), and 5 are `Option.flatMap` (2024 Day24:93, Day21/Spec:50, Day21/Tests:87 and :93, 2020 Day11/Spec:67; the last by inference from the code, the others from the signatures) |
| `flatMap (x =>` continuing on the next line | 12 | `grep -E 'flatMap \(.*=>$'` **[measured]**; most are nests written over several lines (2024 Day08:49, Day13/Spec:24, Day22/Spec:89), one is an `Option` (2020 Day10:51) |
| `filterMap` lines | 40 | **[measured]**; single-list ones are already well served by `match some` |
| `Each.collect` in a program | 1 | `grep -rl 'Each\.collect'` **[measured]**: 2025 Day02 (and its proof file); every other hit is std, a doc, an example or a benchmark |

So roughly **39 sites** (27 + 12, **[estimated]**: the multi-line ones were
sampled, not all read) would be comprehensions. That is a modest number:
under 0.2% of program lines. What makes it worth asking about is where the
sites are and what they look like:

- They are in specs and tests, the code people read to decide what was
  proved: `2024/Day06/Spec/Spec.sw:39`, `Day22/Spec/Spec.sw:89`,
  `Day13/Spec/Spec.sw:24`, `Day23/Tests/Examples.sw:83`.
- The nesting is noise. `Day22/Spec/Spec.sw:89-91` ends `)))))`. A lambda
  over a pair is written `(((i, x)) => …)` (`2021/Day18/Day18.sw:115`).
  Record results need `({ row, column }: Position)`.
- **`Each` did not take this work.** `Each` landed on 22 October and Day 2
  moved to it on 27 October. Eight of the files in §3 were checked with
  `git log --diff-filter=A`: all were added between 25 October and
  6 November, after `Each` existed, and all used `flatMap` **[measured]**.
  Likely reasons **[my reading]**: two imports and a thunk for a one-line
  list; about 2.8× the run time of `flatMap` on `stitchwort run`
  (each-ability.md, "Costs" **[read]**; not re-measured here); and proofs
  that go through `Each.collectEach` with the continuation given by hand
  before they reach the `flatMap` lemmas (each-ability.md, "Lemmas").

`docs/research/language-productivity.md` §4.1 argued the other way:
"Direct-style effects and `Each` already cover sequencing and
comprehensions." The counts above are the evidence against that for the
pure, list-building case: the feature exists, and people (agents) wrote
`flatMap` nests instead, thirty-nine times.

## 2. What other languages do

One row per idea; the detail and the sources follow. "Skips" means an
element whose pattern doesn't match is dropped without a word.

| Language | Form | Means | Refutable pattern | Two lists side by side | Result |
|---|---|---|---|---|---|
| Haskell | `[e \| p <- xs, c, let d]` | `concatMap` and `if` | skips | extension: `\| y <- ys` | list (any monad with an extension) |
| Python | `[e for x in xs for y in ys if c]` | nested loops | no patterns that fail softly | `zip(xs, ys)` | list, set, dict, lazy generator |
| Scala 2 / 3 | `for (p <- xs; y <- ys if c) yield e` | `flatMap`/`map`/`withFilter` methods of whatever `xs` is | 2: skips; 3: refused unless `case p` | `xs.zip(ys)` | whatever `xs` is |
| F# | `[ for x in xs do for y in ys -> e ]` | a builder; `if` filters, `yield!` splices | n/a here | `List.zip` | list, array, lazy `seq` |
| OCaml | none; `let*` operators | a function call per binding | n/a | `and*` | whatever the operator builds |
| OxCaml | `[ e for x in xs when c ]`, `for … and …` | nested loops | not stated | no (`and` nests too) | list, array |
| Elixir | `for p <- xs, y <- ys, c, do: e` | nested loops | skips | `Enum.zip` | list; `into:` any collectable; `reduce:` a fold |
| Erlang | `[E \|\| P <- Xs, C]` | nested loops | `<-` skips, `<:-` (OTP 28) raises | `&&` (OTP 28) | list, binary, map |
| Lean 4 | none; `for x in xs do` in `do` | `ForIn.forIn`, a fold with early exit | n/a | `for x in xs, y in ys` zips | whatever the loop builds in a `let mut` |
| Idris 2 | `[e \| x <- xs, c]` | `do` and `guard`, any `Monad` + `Alternative` | — | — | any such monad |
| Koka | none; a `choice` effect | handler resumes twice | n/a | n/a | list |
| Rust | none; iterator adaptors | lazy method chain, `collect` | n/a | `.zip()` | any `FromIterator` |
| Julia | `[f(x, y) for x in xs, y in ys]` | N-dimensional array; `for … for …` flattens | n/a | `zip` | array, lazy generator |
| CoffeeScript | `(e for x in xs when c)` | a `for` loop that is an expression | n/a | n/a | array |
| Racket | `(for*/list ([x xs] [y ys] #:when c) e)` | a family of loops | n/a | `for/list` zips, `for*/list` nests | one form per result (`for/vector`, `for/hash`, `for/sum`, `for/fold` …) |

### Haskell

`[ e | p <- l, b, let decls ]`. The 2010 report defines it by five
equations **[verified, H1]**: a guard is `if b then [ e | Q ] else []`, a
generator is `concatMap ok l` where `ok p = [ e | Q ]` and `ok _ = []`, a
`let` wraps the rest, and the end is `[e]`. "If a match fails then that
element of the list is simply skipped over." Lists are lazy, so a
comprehension over an infinite list is fine.

GHC adds three extensions. `ParallelListComp`: `[ (x, y) | x <- xs | y <- ys ]`
zips the branches and "the resulting list will have the same length as the
shortest branch" **[verified, H2]**. `TransformListComp`: SQL-like
qualifiers, `then f`, `then f by e`, `then group by e using f`
**[verified, H3]**. `MonadComprehensions`: the same syntax for any monad,
guards through `guard` **[verified, H4]**. `do`-notation is the general form:
`do {p <- e; stmts}` is `e >>= ok` with `ok _ = fail "..."` **[verified,
H1 §3.14]**, which for lists is the same skip.

*Take:* the five equations; they are the whole semantics, and they target
the functions proofs already know. *Leave:* the `|` and `<-` spelling
(§3, candidate C), the silent skip (D3795), and the three extensions: zip
is a function, and sorting and grouping are pipes after the brackets.

### Python

`[e for x in xs for y in ys if c]`, with `{…}` for sets, `{k: v …}` for
dicts and `(…)` for a lazy generator **[verified, P1]**. The clauses are
read "nesting from left to right", like the loops they replace; PEP 202:
"the last index varying fastest, just like nested for loops" **[verified,
P2]**. The comprehension has its own scope, so its variables "don't leak";
only the leftmost iterable is evaluated outside it **[verified, P1]**. A
later duplicate key in a dict comprehension overwrites the earlier one.

*Take:* the words `for`, `in` and `if`, which most readers already know,
and one scope for the whole form. *Leave:* the result written before the
variables it uses (candidate A keeps it, for comparison); braces for sets
and dicts (braces are records here); a lazy form (Stitchwort has no lazy
lists; streams are a separate proposal).

### Scala

`for (p <- e; p2 <- e2 if g) yield e3`. The specification translates it to
method calls, whatever the type: one generator is `e.map { case p => e' }`,
more are `e.flatMap { case p => for (…) yield e'' }`, a guard is
`.withFilter`, and a definition `p' = e'` after a generator pairs the value
up with it **[verified, S1]**. So the same syntax serves lists, options,
futures and parsers.

In Scala 2 a generator whose pattern can fail is first replaced by
`p <- e.withFilter { case p => true; case _ => false }`: it skips
**[verified, S1]**. Scala 3 changed this: `for (x, y) <- elems yield …`
with `elems: List[Any]` is refused (a warning from 3.2), and "the filtering
functionality can be obtained in Scala 3 by prefixing the pattern with
`case`": `for case (x, y) <- elems yield (y, x)` **[verified, S2]**.

*Take:* sugar over the collection's own functions, and Scala 3's lesson
that dropping elements should be asked for. *Leave:* dispatch on whatever
type the first source has. It is why one syntax covers everything, and
also why a Scala `for` that mixes an `Option` and a `List` fails with a
type error about `flatMap`; in Stitchwort abilities (`Abort`, `Fail`,
`Each`) already give the other monads a direct style.

### F#

`[ for i in 1..10 -> i * i ]`; longer forms use `do`, with `yield` implied
in most cases, nested `for`s, an `if` with no `else` as a filter, and
`yield!` to splice a whole sequence in **[verified, F1, F2]**. The same
body in `seq { }` is lazy, in `[ ]` a list, in `[| |]` an array.

*Take:* the variables first, then an arrow, then the result
(`for i in 1..10 -> i * i`); and splicing, which here is the existing
spread: `[for row in rows => ..row.cells]` (§4.7). *Leave:* statements
inside the brackets.

### OCaml

No comprehension in the language. Binding operators (`let*`, `and*`,
`let+`) turn `let* x = e1 in e` into `( let* ) e1 (fun x -> e)`
**[verified, O1]**; the manual's examples are options and zipped sequences,
and it doesn't mention comprehensions. Jane Street's OxCaml adds them:
`[ body for x in xs when c ]`, with `for … and …` evaluating both sources
before iterating and later iterators "vary faster" **[verified, O2]**.

*Take:* nothing new. The `let*` route is what `Each` already is.

### Elixir and Erlang

Elixir: `for x <- [1, 2], y <- [2, 3], do: x * y`. Filters are bare
expressions between generators. "Generators can also be used to filter as
it removes any value that doesn't match the pattern." `into:` picks the
result collection, `uniq: true` drops repeats, and `reduce:` turns the
whole form into a fold **[verified, E1]**.

Erlang: `[Expr || Pattern <- List, Filter]`, with binary and (OTP 26) map
forms. OTP 28 added *strict* generators, `Pattern <:- List`, which raise
where `<-` skips, and the documentation calls them better practice where
either works; it also added zip generators, `P <:- Xs && Q <:- Ys`
**[verified, E2]**.

*Take:* Erlang, after thirty years of the silent skip, added the strict
form and recommends it: the second language (with Scala) to walk it back.
*Leave:* `into:`/`reduce:` options; `|> .toSet` and `.foldLeft` after the
brackets say the same with words Stitchwort already has.

### Lean 4, Idris 2, Agda

Lean's reference describes `for x in e do s` inside `do`, for any type with
a `ForIn` instance, with `break`, `continue` and `let mut`; several
clauses, `for x in xs, y in ys`, iterate "in parallel, until at least one
of them is exhausted" **[verified, L1]**. That page doesn't mention
comprehensions, and community threads say Lean has none built in and show
macros that define one **[unverified beyond those threads, L2]**. Proofs
about such loops are proofs about `forIn`, a fold; Lean code that is proved
about is usually written with `List.map`/`List.flatMap` instead
**[my reading, unverified]**.

Idris 2 has comprehensions for anything with `Monad` and `Alternative`:
guards become `guard`, then the form becomes `do`-notation; its example is
over `Maybe`, `[ x' + y' | x' <- x, y' <- y ]` **[verified, I1]**. Agda was
not looked up **[unverified]**.

*Take from Lean:* a prover gets by without comprehensions when the list
functions and their lemmas are good, which is the bar this proposal has to
clear. *Leave:* loops with mutable variables.

### Koka and Unison

Koka's book has no comprehension syntax (the word doesn't occur in it
**[verified, K1]**). Its nondeterminism example is an effect, `effect ctl
choice() : bool`, with a handler that resumes twice, `ctl choice()
resume(False) ++ resume(True)`, and a `return(x) [x]` clause **[verified,
K1]**: `Each.fork` and `Each.collect` exactly. Whether Unison's base
library has an `Each`-like ability could not be confirmed (two searches and
Unison Share's page returned nothing usable) **[unverified]**.

*Take:* the effect is the right tool for searches, and is what Stitchwort
has. Neither language offers evidence that it replaces a comprehension for
plain list building: Koka's own list code uses `map` and friends.

### Rust

No comprehensions. Iterators are lazy, adaptors (`map`, `filter`,
`flat_map`) return iterators, and `collect` builds a collection
**[verified, R1]**. I found no RFC deciding against comprehensions; the
only statement found is a 2013 mailing-list reply quoting Tim Chevalier:
the team was "vanishingly unlikely to add list comprehensions at this
point", being focused on removing features **[verified as quoted
second-hand, R2]**. Macro crates fill the gap.

*Take:* Rust shows method chains are enough for one list. Its nested case
(`xs.iter().flat_map(|x| ys.iter().map(move |y| …))`) is the same shape
Stitchwort has in §1, and is widely found awkward **[my reading]**.

### Julia, CoffeeScript, Racket

Julia: `[f(x, y) for x in xs, y in ys]` gives a two-dimensional array;
writing `for` twice (`[(i, j) for i=1:3 for j=1:i]`) lets the second range
depend on the first and "the result is always 1-d"; `if` filters
**[verified, J1]**. CoffeeScript: `(name for name in list when name.length
< 5)`; "comprehensions replace (and compile into) `for` loops" and are
expressions **[verified, C1]**. Racket has a family: `for/list` draws "an
element from each sequence" (a zip), `for*/list` nests, clauses take
`#:when`, `#:unless`, `#:break`, `#:final`, and there is a form per result:
`for/vector`, `for/hash`, `for/sum`, `for/and`, `for/or`, `for/first`,
`for/fold` **[verified, K2; `for/set` is on another page, unverified]**.

*Leave:* Julia's comma-versus-`for` distinction and Racket's
`for`-versus-`for*`: two spellings one character apart with different
meanings. A comma here always nests. Racket's result forms are, in
Stitchwort, methods after the brackets (`.sum`, `.all`, `.find`).

### What the review says overall

1. Every comprehension is nested loops, first generator slowest. No
   disagreement anywhere.
2. Languages with good proofs or strong types define it by translation to
   list functions (Haskell, Scala, Idris); that is the orchestrator's
   hypothesis, and the review supports it.
3. The silent skip of non-matching elements is the one part two languages
   have since reversed (Scala 3, Erlang/OTP 28).
4. Zip, sort, group, target collection and fold options exist somewhere,
   and each is a library call in the languages that lack the syntax.

## 3. Candidate spellings

Three real candidates and one rejected. `e` is the result, `c` a `Bool`.

| | Spelling | Like |
|---|---|---|
| **A** | `[e for x in xs, y in ys, if c]` | Python, Julia, OxCaml: result first |
| **B** | `[for x in xs, y in ys, if c => e]` | F#, Scala, Elixir: variables first; `=>` as in a `match` alternative |
| **D** | `for x in xs, y in ys, if c yield e` | Scala, without brackets |
| C (rejected) | `[e \| x <- xs, y <- ys, c]` | Haskell, Erlang |

### Clashes with what exists

| Existing syntax | A | B | D | C |
|---|---|---|---|---|
| `for` | new keyword. Not in the keyword table (`crates/syntax/src/lexer.rs:205-240` **[read]**) and not used as a name in `aoc`, `games`, `tools`, std or `examples` (grep found none **[measured]**, comments filtered roughly) | same | same, plus `yield` (also new; not checked for use as a name) | none |
| `x in c` (membership, a keyword and operator) | After `for`, the parser reads a pattern, then `in`, then the source at range precedence (tighter than `in` and the comparisons, `docs/syntax.md` "Ranges"), so `for x in 0 ..< n` needs no brackets and a membership test in a source does | same | same | none |
| Is `, x in allowed` a generator or a test? | A guard is always `if c`, so anything else after a comma is a generator | same | same | generators have `<-`, so guards are bare |
| `[a, b]`, `[x, ..xs]` list literals | `[e` then `for`: the first item is followed by `for` instead of `,` or `]`. A comprehension is the only item | `[` then `for`: known at the first token | no brackets | `[e` then `\|` |
| `match \| …`, `matches \| …`, or-patterns | none | none | none | **clash**: `[scan \|> match some \| Corrupted c => c \| x <- xs]`; `\|` already ends a result and starts an alternative (partial-lambdas.md §5.2). Rejected for this |
| `=>` (lambda, alternatives, `∃ (x: T) => P`) | none | the guard and the last source are read as a `match` guard is today (`\| p if c => e`, `docs/syntax.md` "Guards"): they stop at `=>`. Same rule, so no new ambiguity | none | none |
| `\|>` pipes | `[…] \|> .toSet` | same; inside, the result runs to the `]` | the result takes everything to the right, as a lambda does, so piping the whole needs brackets: `(for … yield e) \|> .toSet` | same as A |
| Ranges | `for x in 0 ..< n`; `W-RANGE-IN-BRACKETS` is unaffected (it is for a literal whose only item is a range) | same | same | same |
| Record braces | `[{ row, column } for …` reads fine; `{k: v for …}` for maps is not proposed | fine | fine | fine |
| `NonEmptyList` brackets | a comprehension may be empty, so it is always a `List`; where a `NonEmptyList` is expected the error should say so | same | n/a | same |
| Layout | inside brackets, so lines continue freely (assumed from "Type synonyms and bracket layout"; not checked in the parser **[unverified]**) | same | needs a layout rule for where the form ends | same |
| `some` (the word in `match some`) | reused before a pattern that may not match, if D3795 says mark it | same | same | — |

### Ten real lines, each way

`List.range a b` and `a ..< b` are the same term (`docs/syntax.md`,
"Ranges"), so the rewrites use the range. The `some` mark (examples 6 and
7) is D3795's recommended answer. Type notes on records are kept; §4.8
says when they could go.

```
-- 1. aoc/src/Aoc/Year2024/Day06/Spec/Spec.sw:39
now  List.range 0 lab.height |> .flatMap (row => List.range 0 lab.width |> .map (column => ({ row, column }: Position)))
A    [({ row, column }: Position) for row in 0 ..< lab.height, column in 0 ..< lab.width]
B    [for row in 0 ..< lab.height, column in 0 ..< lab.width => ({ row, column }: Position)]
D    for row in 0 ..< lab.height, column in 0 ..< lab.width yield ({ row, column }: Position)

-- 2. aoc/src/Aoc/Year2024/Day22/Spec/Spec.sw:89-91
now  changes.flatMap (first => changes.flatMap (second => changes.flatMap (third => changes.map (fourth => ({ first, second, third, fourth }: Changes)))))
A    [({ first, second, third, fourth }: Changes) for first in changes, second in changes, third in changes, fourth in changes]
B    [for first in changes, second in changes, third in changes, fourth in changes => ({ first, second, third, fourth }: Changes)]
D    for first in changes, second in changes, third in changes, fourth in changes yield ({ first, second, third, fourth }: Changes)

-- 3. aoc/src/Aoc/Year2024/Day23/Tests/Examples.sw:82-84
now  names |> .flatMap (one => names.flatMap (two => names.map (three => { members = [one, two, three].toSet }))) |> .toSet
A    [{ members = [one, two, three].toSet } for one in names, two in names, three in names] |> .toSet
B    [for one in names, two in names, three in names => { members = [one, two, three].toSet }] |> .toSet
D    (for one in names, two in names, three in names yield { members = [one, two, three].toSet }) |> .toSet

-- 4. aoc/src/Aoc/Year2024/Day13/Day13.sw:77-79
now  List.range 0 (limit + 1) |> .flatMap (aPresses => List.range 0 (limit + 1) |> .filter (machine.wins aPresses) |> .map (tokens aPresses)) |> .minimum
A    [tokens aPresses bPresses for aPresses in 0 ..= limit, bPresses in 0 ..= limit, if machine.wins aPresses bPresses] |> .minimum
B    [for aPresses in 0 ..= limit, bPresses in 0 ..= limit, if machine.wins aPresses bPresses => tokens aPresses bPresses] |> .minimum
D    (for aPresses in 0 ..= limit, bPresses in 0 ..= limit, if machine.wins aPresses bPresses yield tokens aPresses bPresses) |> .minimum

-- 5. aoc/src/Aoc/Year2021/Day18/Day18.sw:115
now  numbers.withIndex |> .flatMap (((i, x)) => numbers.withIndex |> .filterMap (match some | (j, y) if i != j => (x, y)))
A    [(x, y) for (i, x) in numbers.withIndex, (j, y) in numbers.withIndex, if i != j]
B    [for (i, x) in numbers.withIndex, (j, y) in numbers.withIndex, if i != j => (x, y)]
D    for (i, x) in numbers.withIndex, (j, y) in numbers.withIndex, if i != j yield (x, y)

-- 6. aoc/src/Aoc/Year2020/Day20/Day20.sw:187-188
now  image.rows.withIndex.flatMap (((row, pixels)) => pixels.withIndex.filterMap (match some | (column, Rough) => [row, column]))
A    [[row, column] for (row, pixels) in image.rows.withIndex, some (column, Rough) in pixels.withIndex]
B    [for (row, pixels) in image.rows.withIndex, some (column, Rough) in pixels.withIndex => [row, column]]
D    for (row, pixels) in image.rows.withIndex, some (column, Rough) in pixels.withIndex yield [row, column]

-- 7. aoc/src/Aoc/Year2021/Day04/Day04.sw:78-79
now  List.range 0 game.draws.length |> .flatMap (turn => turns.filter (((won, _)) => won == turn) |> .map (((_, board)) => board.score game.draws turn))
A    [board.score game.draws turn for turn in 0 ..< game.draws.length, (won, board) in turns, if won == turn]
B    [for turn in 0 ..< game.draws.length, (won, board) in turns, if won == turn => board.score game.draws turn]
D    for turn in 0 ..< game.draws.length, (won, board) in turns, if won == turn yield board.score game.draws turn

-- 8. aoc/src/Aoc/Year2024/Day08/Day08.sw:47-52
now  city.antennas |> .flatMap (antenna => city.antennas |> .filter (other => antenna.frequency == other.frequency && antenna.position != other.position) |> .map (other => (antenna.position, other.position)))
A    [(antenna.position, other.position) for antenna in city.antennas, other in city.antennas, if antenna.frequency == other.frequency && antenna.position != other.position]
B    [for antenna in city.antennas, other in city.antennas, if antenna.frequency == other.frequency && antenna.position != other.position => (antenna.position, other.position)]
D    for antenna in city.antennas, other in city.antennas, if antenna.frequency == other.frequency && antenna.position != other.position yield (antenna.position, other.position)

-- 9. aoc/src/Aoc/Year2020/Day17/Tests/Examples.sw:53
now  range.flatMap (x => range.flatMap (y => range.map (z => ({ coordinates = [x, y, z] }: Cube))))
A    [({ coordinates = [x, y, z] }: Cube) for x in range, y in range, z in range]
B    [for x in range, y in range, z in range => ({ coordinates = [x, y, z] }: Cube)]
D    for x in range, y in range, z in range yield ({ coordinates = [x, y, z] }: Cube)

-- 10. games/rogue/src/Rogue/Tests/Generate.sw:16
now  seeds.flatMap (seed => List.range 1 (deepest + 1) |> .map (depth => planned seed depth))
A    [planned seed depth for seed in seeds, depth in 1 ..= deepest]
B    [for seed in seeds, depth in 1 ..= deepest => planned seed depth]
D    for seed in seeds, depth in 1 ..= deepest yield planned seed depth
```

(Examples 3, 4 and 8 are written over several lines in the files; they are
joined here so the four forms compare. Example 2 is 4 short lines today.)
Over the ten, `now` is 1,303 characters, A 1,017 (22% fewer), B 1,047 (20%
fewer) and D 1,061 (19% fewer) **[measured]**, counting the lines above; A and B differ
only in order and the `=>`. The larger gain is the nesting: no lambdas and no
runs of closing brackets.

A long one breaks at the qualifiers. Example 8 in B, as the formatter
would lay it out **[sketch]**:

```
def City.antennaPairs (city: City): List (Position, Position) :=
  [ for antenna in city.antennas,
        other in city.antennas,
        if antenna.frequency == other.frequency && antenna.position != other.position =>
    (antenna.position, other.position) ]
```

### Which

- **A** is the one most people have seen, and it reads like set-builder
  notation, which suits a statement: `p ∈ [(x, y) for x in xs, y in ys]`.
  Its cost: the result uses names bound to its right, the only place in
  Stitchwort where that would be so. An editor can't complete `row` in the
  result until the generators are typed, and errors in the result are
  reported before the text that explains them.
- **B** keeps Stitchwort's one direction: names are bound, then `=>`, then
  used, as in `x => e`, `| p if c => e`, `∃ (x: T) => P`. The opening
  `[for` says at once that this isn't a list literal. Its cost: less
  familiar than Python's, and the result (often the interesting part) comes
  last.
- **D** needs no brackets and suits long, many-line searches, but it
  doesn't look like a list, needs brackets to pipe, and needs two keywords
  and a layout rule.

**Recommended: B**, for consistency with every other binder; A is a
respectable second, and the choice is Matt's (D3794). The semantics below
are the same for all three.

## 4. Semantics

### 4.1 What it means

Qualifiers, separated by commas, the first always a generator:

| Qualifier | Meaning |
|---|---|
| `p in xs` | for each element of the list `xs`, matched against the pattern `p` |
| `some p in xs` | the same, keeping only elements that match `p` (if D3795 says mark it) |
| `if c` | keep this combination only if `c` |
| `let p := e` | a name for later qualifiers and the result |

It means the nested loops, first generator slowest, results in order:
Haskell's five equations. The compiler writes them with the list functions
a person would use, so that the term is the hand-written one:

| Shape | Becomes |
|---|---|
| last generator, nothing after it | `xs.map (p => e)` |
| last generator with guards, or `some p` | `xs.filterMap (p => if c then Some e else None)`; with `some`, `xs.filterMap (match some \| p if c => e)` |
| an earlier generator | `xs.flatMap (p => rest)` |
| an earlier generator with guards, or `some p` | `xs.flatMap (p => if c then rest else [])`; with `some`, `xs.flatMap (match \| p if c => rest \| _ => [])` |
| `let p := e` | `let p := e` in the enclosing lambda's body |

`List.flatMap`, `List.map` and `List.filterMap` are the library's, by
identity, as a range is the library's `List.range` and a spread the
library's `List.append`: a program's own `flatMap` isn't picked up.

So example 1 is exactly `(0 ..< lab.height).flatMap (row => (0 ..<
lab.width).map (column => …))`: the term in the file today.

*Calls I made:* guards go into `filterMap` with an `if`, not
`.filter … |> .map`. One pass, no list in between, and abilities run per
element in reading order (§4.5); the price is that a guard's hand-written
`filter`/`map` form (examples 4, 7, 8) is an equal list but not the same
term, bridged by one lemma (§5.3). A lane may revisit this.

### 4.2 Scope and order

Each qualifier sees the names of those before it; the result sees all;
nothing leaks out (Python's and Elixir's rule). A later generator's source
may use earlier names (`b in a ..= n`), and is computed once per outer
element. The first source is computed once.

### 4.3 Patterns

Any pattern a lambda takes today (`docs/syntax.md`, "Patterns in `let` and
lambdas"): `(i, x) in pairs`, `{ name, .. } in people`. No doubled
brackets. A pattern that doesn't cover the type is D3795: recommended, an
error (`E-FOR-REFUTABLE`, say) whose fix adds `some`, and `some` on a
pattern that always matches gets `W-MATCH-TOTAL`, as `match some` does.

### 4.4 Sources and results: lists only

A source is a `List`. A `Set` or `Map` is `s.toList`, an `Option` isn't a
source. The result is a `List`; other collections are a method after it,
`[…].toSet`, `[…] |> .toMap`, as the repo's style already says.

Not proposed, with reasons:

- **Scala's dispatch on the source's type.** Goals would show different
  functions for the same syntax, and `Option`/`Abort`, `Result`/`Fail` and
  choice/`Each` already have direct style.
- **Set and map forms.** Braces are records; `Set.map` needs an `Ord`, and
  the lemmas are about lists.
- **Zip generators** (Haskell's second `|`, Erlang's `&&`, Lean's and
  Racket's side-by-side `for`): write `(a, b) in xs.zip ys`, or
  `(i, x) in xs.withIndex`. One meaning for the comma. Could be added
  later without breaking anything.
- **Sorting, grouping, `reduce:`, `uniq:`**: pipes after the brackets.

### 4.5 Abilities

`List.map`, `List.flatMap` and `List.filterMap` take functions with any
row (`(f: a → {e} List b) → {e} List b`,
`crates/elab/src/std/List/Toolkit.sw:1020`, `:31`, `:235` **[read]**), so
sources, guards and the result may use abilities, and the comprehension's
row is theirs together. They run in loop order: for each element, its
guards, then what is inside it. `[for line in lines => Fail.need (parse
line) "bad line"]` works. Nothing new is needed; it is what the calls do
today.

### 4.6 Termination

Nothing to prove. The three functions are structural recursions over
finite lists; a comprehension adds no recursion of its own. There are no
lazy or infinite lists, so nothing like Haskell's `[x | x <- [1..]]`;
streams (docs/proposals/streams.md, undecided) are out of scope.

### 4.7 A spread as the result

`[for row in rows => ..row.cells]` splices each result in: the last
generator becomes a `flatMap` instead of a `map` (F#'s `yield!`). It is
the existing spread, in the one place a comprehension has an item. It
covers `2024/Day08/Day08.sw:85` (two results per element) and
`2020/Day20/Day20.sw:209`. Optional; a later stage.

### 4.8 Types

The simplest implementation lowers the syntax to the calls and lets them
be checked as they are today, so a record result still needs its type
note where it does now. A comprehension checked as its own form could
check the result against the expected element type first and drop most of
those notes **[estimated; depends on how expected types reach a lambda's
body, not investigated]**. Worth a look in stage 1, not promised.

## 5. Proofs and goals

### 5.1 What the kernel and the tactics see

Ordinary calls of `List.flatMap`, `List.map`, `List.filterMap` on
lambdas. No new term form, nothing in `docs/core.md`. `rewrite`, `cases`,
`byComputing`, `byWalking` and `byFacts` work on the term, so they see
those calls and need no change. A `some` generator's lambda is a clause
lambda, a lifted `match`, with what partial-lambdas.md §5.5 says about
those. A comprehension in a spec and the same one in a program are the
same term when their parts are.

### 5.2 Which lemmas apply

Already in std **[read]**:

| Fact | Lemma |
|---|---|
| `y ∈ xs.flatMap f ↔ ∃ x, x ∈ xs ∧ y ∈ f x` | `List.memFlatMap` (`List/Membership.sw:173`), with `memFlatMapIntro`/`Elim` |
| membership in a `map` | `List.memMap`, `List.memMapElim`, `List.memMapPair` |
| membership in a `filterMap` | `List.memFilterMap` (`List/Filter.sw:703`), with `Intro`/`Elim` |
| `flatMap` over `++`, of `concat`, equal functions | `List.flatMapAppend`, `flatMapConcat`, `flatMapCong`, `flatMapEqConcatMap` |
| sums | `List.sumByFlatMap` (used by Day 2's proof, each-ability.md) |
| ranges | `List.memRange`, read by `arithmetic` and `auto` |

Compare `Each`: the same proof first applies `Each.collectEach` with the
continuation written out, once per generator, to arrive at these.

### 5.3 A small lemma set to add

| Lemma | Says | Why |
|---|---|---|
| `List.filterMapIf` | `xs.filterMap (x => if p x then Some (f x) else None) = xs.filter p \|> .map f` | moves a guard to the `filter`/`map` lemmas, and bridges to hand-written code |
| `List.memFilterMapIf` | `y ∈ … ↔ ∃ x, x ∈ xs ∧ p x ∧ y = f x` | the guard's membership fact in one step |
| `List.memFlatMapMap` | `y ∈ xs.flatMap (x => (g x).map (f x)) ↔ ∃ x z, x ∈ xs ∧ z ∈ g x ∧ y = f x z` | the two-generator fact in one step; the grid lemmas in AoC proofs are instances |
| `List.flatMapIf` | `xs.flatMap (x => if p x then g x else []) = (xs.filter p).flatMap g` | a guard on an earlier generator |
| `List.lengthFlatMapConst` | every `f x` of length `n` gives `xs.length * n` | "the grid has height × width positions" |

Whether these exist under other names was not checked beyond the grep in
§1's style (`^theorem List\.(flatMap|memFlatMap|filterMap…)`); the lane
looks first.

### 5.4 How a comprehension prints in goals

Two honest options.

- **As its calls.** The goal shows `(0 ..< h).flatMap (row => (0 ..<
  w).map (column => …))`. It is what the lemmas name, and nothing is
  built. It reads worse than the source, and the reader has to connect the
  two.
- **As written** (recommended, D3796). The printer shows a
  `flatMap`-of-lambda chain ending in `map` or `filterMap` as a
  comprehension, when it has two or more generators. It is the rule ranges
  follow: `List.range a b` prints as `a ..< b` whoever wrote it. A single
  `xs.map (x => e)` stays as it is, since nobody wants every `map` shown
  as a comprehension; so a one-generator comprehension prints as its
  call. After `rewrite List.memFlatMap` takes a layer off, what is left
  prints as what it then is.

With "as written", the reader needs to get from the notation to the
lemma. Three aids, all cheap: hovering `for` shows the calls it means
("means: `xs.flatMap (x => ys.map (y => e))`"); a failed `rewrite` on a
goal containing a comprehension adds a note naming `List.memFlatMap`;
and the membership lemmas in §5.3 are stated so that their left side
prints as a comprehension, so `stitchwort search` finds them from the
goal.

### 5.5 Later, if the pilot shows the need: a reading

The natural fact about a comprehension is its set-builder reading:

```
p ∈ [for row in 0 ..< h, column in 0 ..< w, if c => e]
↔ ∃ row column, row ∈ 0 ..< h ∧ column ∈ 0 ..< w ∧ c ∧ p = e
```

`h.read` on a membership hypothesis could give the right side, composed by
the elaborator from `memFlatMap`, `memFilterMapIf` and `memMap` (it
generates a proof term, so it is Opus's, and the kernel checks it). Per
the walk/byFacts experience (savings well under the sketches), this is
built only after a hand-written pilot shows how many lines it saves.

## 6. Tooling

| Tool | What changes |
|---|---|
| Parser and lowering | a `NodeKind` and mark for the comprehension and its qualifiers; lowering to the calls (`docs/syntax.md`, "Where to add syntax"). `for` joins the keyword table |
| Rust formatter (`crates/fmt`) | one line if it fits; else one qualifier per line and the result on its own (the layout in §3). A syntax addition, so allowed under the freeze (D3677) |
| `tools/fmt` | refuses a file containing one, as for any construct outside its slices; left alone for now, as Matt has said. Moving it into a slice later is a scope decision (D3688, D3704) |
| LSP | `for`/`in`/`if`/`some` as keywords in semantic tokens (generated from the keyword table); hover on a bound name gives its type, on `for` the expansion; rename and go-to-definition work through the lowered lambdas' spans; a `?` in the result shows the generators' names in scope |
| Lints | new `comprehension` (`L-COMPREHENSION`), a hint at first: fires on a `flatMap` whose lambda's body is a `map`, `flatMap` or `filterMap` on a lambda. For the `flatMap`/`map` shapes the fix is *same term*, so `lint --fix` may apply it and every hash is kept. `match-some`, `match-lambda` and `matches` are unchanged: for one list, `xs.filterMap (match some \| …)` remains the form, and no lint pushes a single `map` into brackets |
| Errors | `E-FOR-REFUTABLE` (with the `some` fix); a source that isn't a `List` says so and suggests `.toList`; a `NonEmptyList` expected says a comprehension may be empty; Python's `for x in xs for y in ys` gets a parse error that says "use a comma" |
| Docs | `docs/syntax.md` (a section beside "Ranges", and the crib); `docs/guide/04-functions.md` or `06`, with checked examples; a feature-tour page (`web/guide/46-comprehensions.sw`): newcomers will enjoy it; `18-each.sw` and the `Each` section reworded (§7) |

## 7. `Each`

Keep all of it. Change how it is described.

| Job | Use | Why |
|---|---|---|
| A list built from lists, with tests | comprehension | shorter, `flatMap` speed, list lemmas directly |
| One list, keep and transform | `.map`, `.filter`, `.filterMap (match some \| …)` | already good; unchanged |
| Choices made inside helper functions, or recursion that chooses at each level (backtracking) | `Each` | a comprehension's generators are all in one place; `each` can be called anywhere under the handler |
| Choice with other abilities between the choices, giving up on a branch or on everything (`Abort` inside or outside) | `Each.collectIn` | the handler order decides what "give up" means |
| A search whose shape depends on earlier results over many lines | `Each`, or a comprehension with `let`s; whichever reads better | |

Changes:

- `docs/syntax.md` "Each", `web/guide/18-each.sw` and each-ability.md's
  title ("list comprehensions as an ability") present it as the ability
  for searches and choice; the comprehension page links to it for those.
- Day 2 (`aoc/src/Aoc/Year2025/Day02/Day02.sw`) becomes the pilot:

  ```
  def allTemplatesForRange (range: Range): List RepetitionTemplate :=
    let maxDigits := (Nat.digits range.to).length
    [for blockLength in 1 ..= maxDigits, copies in 2 ..= maxDigits, if blockLength * copies <= maxDigits =>
      { blockLength, copies }]
  ```

  Its proof drops the `collectEach`/`collectRequire` steps and starts at
  `List.sumByFlatMap`. Its ×300 run should return from 1.55 s to about the
  0.56 s of the note's `flatMap` control **[estimated from each-ability.md's
  table; the verifier or Overmind measures it]**.
- Nothing in `Std.Each` is retired: `fork`, `stop`, `each`, `require`,
  `collect`, `collectIn` and the four lemmas all serve the search case.
  With Day 2 moved, no program in the repo uses `Each`; it then stands on
  its examples and tests until a search needs it. That is a fair thing to
  know, not a reason to remove it.

## 8. Recommendation and end state

**Build it, as sugar over the list functions, spelled B.** The
orchestrator's hypothesis holds up: the review found that the languages
with proofs or strong types define comprehensions exactly this way, the
functions are already ability-polymorphic, and the lemmas exist. Two
changes to the hypothesis: a pattern that may not match should be marked
(`some`), not skip silently, as Scala 3 and Erlang now prefer and as
`match` versus `match some` already says here; and guards go to
`filterMap`, not `filter` then `map`.

End state: one way to build a list from several lists, which reads as a
sentence, prints in goals as written, is the same term as the calls it
stands for, and costs nothing at run time; `Each` for searches; pipes and
`match some` for one list.

What it costs: a keyword (`for`), a second spelling for `flatMap`/`map`
nests (the lint and the printer keep code and goals to one), about four
lanes (§9).

What it rules out: `for` as a name; a later Scala-style "any monad"
comprehension under the same brackets (abilities are the answer to that).

**The case against**, so it is on the table: 39 sites is small; pipes
handle one list well; every new form is more to learn and to keep in two
formatters. If Matt prefers no syntax, the cheap alternative is library
only: `List.product xs ys` (taken: it multiplies) or `List.pairsOf xs ys`
and `List.grid height width`, which would cover about half the sites
**[estimated]** without the guards and patterns.

### Questions for Matt

**D3793 (Matt, 29 Nov 2026: yes): Add list comprehensions, as sugar the compiler turns into
`flatMap`/`map`/`filterMap` (not built on `Each`)?** [rec: yes]
*Problem:* a list built from two or more lists is a nest of lambdas and
brackets today, about 39 places, many in specs; `Each.collect` was meant
for it and one program uses it. *Change:* a comprehension form that means
exactly those calls. *Effect:* those places read as one line each (about a
fifth shorter in the ten examples, and flat instead of nested), run at `flatMap` speed (`Each`
measured about 2.8× slower), and proofs use the existing list lemmas; the
kernel sees nothing new.

**D3794 (Matt, 29 Nov 2026: B): Which spelling?** [rec: B, `[for x in xs, y in ys, if c => e]`]
*Problem:* the spelling is user-visible language. *Options:* A,
`[e for x in xs, y in ys, if c]` (Python's order, most familiar, result
first); B (names bound before they're used, `=>` as in a `match`
alternative, like every other binder in Stitchwort); D, `for … yield e`
without brackets. *Effect:* B keeps one reading direction and helps
completion and error order; A is the choice if familiarity matters more.
Ten real lines in each are in §3.

**D3795 (Matt, 29 Nov 2026: yes): A generator whose pattern doesn't match every element, such as
`(column, Rough) in pixels.withIndex`: require a mark?** [rec: yes,
`some (column, Rough) in …`; without it, an error whose fix adds `some`]
*Problem:* Haskell, Elixir and Scala 2 silently drop the elements that
don't match, which hides a mistyped pattern. *Change:* dropping is asked
for with the word `match some` already uses. *Effect:* a plain generator
never loses elements, as a plain `match` never drops a case; Scala 3
(`case`) and Erlang/OTP 28 (strict generators) moved the same way. The
cost is a word, and "for some" reading oddly when it is the first
generator. Alternatives: skip silently; or no skipping at all (write the
`filterMap`).

**D3796 (Matt, 29 Nov 2026: no for now, show the calls; may revisit): In goals, hovers and errors, show a comprehension as written
(not as its `flatMap` calls)?** [rec: yes, for two or more generators]
*Problem:* a sugar that shows its expansion in goals reads badly, but the
lemmas are named after the calls. *Change:* the printer shows such
`flatMap`/`map` chains as comprehensions, whoever wrote them (the rule
ranges follow), and the hover on `for` shows the calls. *Effect:* goals
match the source; a hand-written nest also prints as a comprehension; a
single `map` is left alone.

### Calls I made (reversible; say if you disagree)

- Commas between qualifiers; `if` marks a guard; `let p := e` allowed.
- Lists in, a list out; no zip generators, set or map forms, or options.
- Guards compile to `filterMap` with an `if` (§4.1).
- The `comprehension` lint starts as a hint.
- A spread as the result (§4.7) and the reading (§5.5) are later stages.
- `tools/fmt` refuses comprehensions; no slice work.

## 9. Implementation sketch

The kernel never sees a comprehension: lowering produces calls and
lambdas; the kernel, `docs/core.md`, the check cache format, the
evaluator, the JS and native backends and the runtimes don't change.
Existing hashes don't move (nothing existing is re-lowered).

Estimates are agent time, set from similar lanes (clause lambdas, ranges)
at their actual rather than estimated times **[estimated; I did not look
up those lanes' recorded times]**.

## Tickets to file

In order; 2-5 can run side by side once 1 is merged.

| # | Lane | Model | Est. | Targeted tests |
|---|---|---|---|---|
| 1 | Syntax: keyword `for`, the parser node, lowering to the calls (§4.1), `E-FOR-REFUTABLE` and the other errors, the Rust formatter rule, `docs/syntax.md` and the guide section. Look at checking the result against the expected element type (§4.8) and report | Opus (core syntax, D2506) | 60 min | new `examples/accept/comprehension*.sw` and `examples/reject/comprehension-*.sw` by name; the formatter's test for the new example; `dev tree --spans` on the new files; hash snapshots for new examples only |
| 2 | Printing: goals, hovers and errors show two-or-more-generator chains as comprehensions; hover on `for` shows the calls; LSP semantic tokens (after D3796) | Sonnet | 40 min | a goal-printing example with a comprehension and a hand-written nest; the round-trip test that printed text parses back to the same term; one LSP hover test |
| 3 | Std lemmas of §5.3, after looking for existing ones | Sonnet | 30 min | `check --std` on the one file edited; the native pins if std core is touched |
| 4 | Lint `comprehension` with its same-term fix, then apply it to `aoc/` and `games/rogue` | Sonnet for the lint (40 min); DeepSeek for the sweep (30 min) | 70 min | `examples/accept/lint-comprehension.sw`, one not-firing case; for the sweep, `check` of each namespace edited, and the hash snapshots unchanged (same term) |
| 5 | Pilot and docs: Day 2 moved from `Each` to a comprehension with its proof; the feature-tour page; `Each` docs reworded (§7); report proof lines before and after, and whether the reading (§5.5) would have helped | Sonnet | 45 min | `check` of `Aoc.Year2025.Day02` and its tests by name; the tour page's check |
| 6 | Only if 5's report earns it: the membership reading (§5.5), from a short design addendum | Opus (generates proof terms) | 60 min | new examples by name; all of `examples::soundness` is not needed (no kernel change), but the Opus review of generated terms is (D2364) |
| 7 | Optional: a spread as the result (§4.7) | Sonnet | 30 min | two examples |

No existing ticket is replaced. partial-lambdas.md's set-aside option E
("patterns that skip, in `Each`") is answered by D3795 here.

## Not covered

- Nothing was run: the expansions' exact terms, the bracket layout
  assumption (§3) and the type-note question (§4.8) are for lane 1.
- `yield` was not checked for use as a name (only needed for D).
- The 12 multi-line `flatMap` sites were sampled, not all read.
- Each's 2.8× is from its note, not re-measured.
- Agda, Unison's base library, Racket's `for/set`, and whether any Rust
  RFC decided against comprehensions were not verified.

## Sources

Fetched 29 November 2026.

- [H1] Haskell 2010 Language Report, ch. 3 (§3.11 list comprehensions, §3.14 `do`): https://www.haskell.org/onlinereport/haskell2010/haskellch3.html
- [H2] GHC User's Guide, parallel list comprehensions: https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/parallel_list_comprehensions.html
- [H3] GHC User's Guide, generalised (SQL-like) list comprehensions: https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/generalised_list_comprehensions.html
- [H4] GHC User's Guide, monad comprehensions: https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/monad_comprehensions.html
- [P1] Python Language Reference, expressions (§6.2.6 displays, §6.2.7 generator expressions): https://docs.python.org/3/reference/expressions.html
- [P2] PEP 202, List Comprehensions: https://peps.python.org/pep-0202/
- [S1] Scala 2.13 Language Specification, ch. 6, "For Comprehensions and For Loops": https://scala-lang.org/files/archive/spec/2.13/06-expressions.html
- [S2] Scala 3 Reference, pattern bindings: https://docs.scala-lang.org/scala3/reference/changed-features/pattern-bindings.html
- [F1] F# language reference, lists: https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/lists
- [F2] F# language reference, sequences: https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/sequences
- [O1] OCaml 5.3 manual, binding operators: https://ocaml.org/manual/5.3/bindingops.html
- [O2] OxCaml documentation, comprehensions: https://oxcaml.org/documentation/comprehensions/details/
- [E1] Elixir, `Kernel.SpecialForms.for/1`: https://elixir.hexdocs.pm/Kernel.SpecialForms.html
- [E2] Erlang reference manual, expressions, "Comprehensions": https://www.erlang.org/doc/system/expressions.html
- [L1] The Lean Language Reference 4.27.0, `do`-notation syntax: https://lean-lang.org/doc/reference/4.27.0/Functors___-Monads-and--do--Notation/Syntax/
- [L2] Lean Zulip archive, "list comprehensions" (community, not official): https://leanprover-community.github.io/archive/stream/113489-new-members/topic/list.20comprehensions.html ; a macro recipe: https://leanprover-cookbook.github.io/lean-metaprogramming-recipes/Syntax-and-Macros/Writing-a-Macro/ (both seen as search summaries only, not read in full)
- [I1] Idris 2 documentation, interfaces ("Monad comprehensions", `!`-notation): https://idris2.readthedocs.io/en/latest/tutorial/interfaces.html
- [K1] The Koka book, §3.4.10 "Resuming more than once" (downloaded and searched): https://koka-lang.github.io/koka/doc/book.html
- [R1] The Rust Programming Language, ch. 13.2, iterators: https://doc.rust-lang.org/book/ch13-02-iterators.html
- [R2] rust-dev mailing list, 13 June 2013 (a reply quoting Tim Chevalier): https://mail-archive.com/rust-dev@mozilla.org/msg04457.html
- [J1] Julia manual, arrays ("Comprehensions", "Generator Expressions"): https://docs.julialang.org/en/v1/manual/arrays/
- [C1] CoffeeScript, "Loops and Comprehensions": https://coffeescript.org/
- [K2] The Racket Reference, iterations and comprehensions: https://docs.racket-lang.org/reference/for.html
