# Review: a `match` on `Array.get` without an `Option` (SW-7569)

An independent review of 53cd37c2a9 and f26b1f3f17, 23 Dec 2026 (Opus).

**Verdict: merge after one fix.** No wrong answer, leak, early free or extra
copy was found. But mutually recursive functions that look up in an array can
get 1.6 to 3.6 times slower, because the guard against unfolding loops only
sees a function that calls itself (finding 1).

## Findings

### 1. Mutually recursive lookups are unfolded, and run up to 3.6 times slower (fix before merging)

`Cx::matcher` refuses a function that calls itself (`!calls(&body.expr, g)`)
and one already being inlined (`self.inlined`). States that call each other
pass both tests, so each state gets a tree of copies of the others, until the
fuel (50 calls a body) runs out. This is the fault the builder found and fixed
for union-find, one function further away.

Repro: K functions `s0`, `s1`, … like this one, where each goes on to
`s(k+1)`, `s(k+2)` or `s(2k+1)` (all mod K), run from `s0` 2,000 times over
an array of 1,000 numbers `(i * i + i / 7) % 3`:

```
def s0 (a: Array Nat): Nat → Nat → Nat
  | Zero, _ => 0
  | Succ fuel, i => match a.get i with
    | None => i
    | Some c =>
      if c == 0 then
        s1 a fuel (i + 1) + c
      else if c == 1 then
        s2 a fuel (i + 1) + 1
      else
        s1 a fuel (i + 1) + i
```

`build --native`, before and after (startup included, on a loaded machine;
instructions repeat to 0.3%):

| K | G instructions | | G cycles | | cycles | executable, MB | |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1.13 | 0.92 | 0.27 | 0.24 | 0.9x | | |
| 5 | 1.13 | 1.69 | 0.27 | 0.44 | 1.6x | 1.69 | 1.89 |
| 7 | 1.13 | 2.50 | 0.28 | 0.63 | 2.2x | 1.71 | 2.44 |
| 12 | 1.14 | 3.37 | 0.28 | 1.01 | 3.6x | 1.76 | 4.19 |

`--optimize` is the same story (K = 12: 0.24 to 0.96 G cycles, and the build
takes 7.8 s where it took 1.3). At K = 7 the program's IR goes from 252 to
2,862 lines. The answers are right.

Only calls that aren't tail calls showed it: the same states with an
accumulator kept their IR's length and their speed.

Suggested fix: refuse a function that can reach itself through any calls, not
only its own (one pass over the call graph for its cycles, before the walk).
The small gain at K = 4 goes too. Add a test like
`a_search_by_lookups_is_not_unfolded` with two or more such functions.

### 2. Copies are put down to the caller of an inlined function (minor)

`run --machine --profile` names the function that copied. Seven copies made
in `bumpAt` are now listed under `loop1`, which `bumpAt` was inlined into. The
counts are the same, and the optimiser's own inlining does this already, so
nothing need change.

### 3. What the tests don't cover (minor)

- Functions that look up and call each other (finding 1), and the fuel limit.
- A helper given a `get` beside an argument that fails or doesn't finish.
  This review ran those by hand; they are right.
- The renaming of a `let` under the `get` (`renamed` in `without_option`):
  `ofMade` runs that code, but no mutant shows a test fails without it.

The builder's mutants cover the rest: an index off by one, a big index taken
as inside, an uncounted element, a read moved to the match, swapped arms,
loops unfolded and a copy that shares all fail a test. The last did only
after f26b1f3f17's changes to the copy test.

## Expressions' 2.4%

The runtime library was compiled differently; no path the program uses was
changed. The 189,000 instructions compiled from the program are the same in
both executables but for addresses. The runtime's functions aren't: about 190
have another size, among them ones this program spends its time in (dropping
a `Value` 962 to 861 instructions, cloning one 379 to 428), though the change
doesn't touch their source. Over five runs of a larger input: instructions
+0.4% every time, cycles +2% by the median, with runs of one executable
spread over 4%. Not a reason to hold the merge.

Linking one compiler's program with the other's runtime would separate the
two directly, but `build` refuses a runtime from other sources.

## Checked and found sound

- **By reading.** The element is read where the `get` was, and only `get`s
  and arithmetic are copied past it. A local that a lambda captures is left
  alone (`reads` counts the capture, `matches_on` doesn't). Inlined bodies
  and `let`s lifted out of the `get` get fresh slots, and
  `slots::apply` packs them afterwards. All arguments that do any work are
  bound in their order. A twin is only inlined into a twin. Inlining ends:
  fuel, size and the `inlined` list.
- **Native code.** `ArrayGetLt` counts the element it reads. Indexes are
  compared unsigned, and one too big for a word is outside. The trap after
  `ArrayGetLt`'s call is only reached where the runtime has panicked.
- **Steps.** `number_cost` is 0 for every array operation, so
  `%ArrayInside` charges nothing for a big index, as argued. Read, not run.
- **`ArrayCopy`.** Always a new buffer with each element counted. Arrays of
  arrays, copies dropped at once and copies of constants are right.
- **Other back ends.** The wire format has the new operations at the end of
  its list. `run --js` compiles from the checked terms, so never sees them,
  and gave the same output on the one program tried.
- **Random programs.** 260 made, 12 refused by the checker (the generator's
  fault), 248 run: small numbers, texts, arrays and records as elements;
  `get` in one and two-way matches, bound, captured, in loops and passed to
  helpers, with `getOr`, `set`, `swap`, `push`, `pop`, `modify` and `copy`;
  indexes up to 10^30; `Fail` and `Partial`; older versions read at the end.
  `run`, `run --machine`, `build --native`, `build --native --optimize` and
  the old compiler's `run --machine` all printed what a Python model of the
  program did.
- **Copies.** On the first 90 of them the profile's count of array copies is the
  same before and after, as it is on two handwritten programs where the
  array has a second name or a row is replaced between the read and the
  match.
- **Leaks.** Peak memory stays at 3 to 4 MB when those two run ten times as
  long.
- **Failures and running forever.** Beside an inlined helper, an argument
  that fails does so first, and one that runs forever still does.

## Not checked

- The browser machine and the Playground, beyond reading the wire format.
- `number_words` at run time.
- How much of `aoc/`, `games/rogue` or `tools/fmt` finding 1 slows: none of
  them was measured.
