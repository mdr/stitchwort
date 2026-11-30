# AoC 2018 day 4: community solutions in other languages

**Date:** 30 November 2026. **Our version:** `aoc/src/Aoc/Year2018/Day04/`.
A `Parse` combinator parser turns each line into a `Record` (a `Timestamp`
record and an `Event`: `BeginsShift guard`, `FallsAsleep` or `WakesUp`).
`reconstructNaps` sorts the records by the derived order on records and
parses them, as mstksg's Haskell does (below): the log is any number of
shifts, a shift is a `BeginsShift` record and any number of naps, and a nap
is a `FallsAsleep` record then a `WakesUp`, giving `Nap`s: a guard and a
half-open range of minutes. It fails, naming the record, if the
records don't make sense (a nap before any shift, a shift starting while the
last guard sleeps, waking while awake, sleeping or waking outside the
midnight hour, a nap crossing days, a guard still asleep at the end). Part 1
groups the naps by guard, takes the guard with the most minutes asleep
(`Map.maxBy`), then that guard's most common minute (`Map.counts`, then
`Map.maxKeyBy`), in direct style under `Abort.toOption`. Part 2 counts
(guard, minute) pairs from a comprehension and takes the largest
(`Map.counts`, `Map.maxKeyBy`). Unproved. The puzzle: an unsorted log of
lines like `[1518-11-01 00:05] falls asleep`; find the guard who sleeps
most and their sleepiest minute, then the guard most often asleep on any
one minute.

**Sources.** The r/adventofcode "2018 Day 4 Solutions" megathread (post
`a2xef8`; 376 comments in the archive against the post's count of 362, 177
top-level, about 159 with code), fetched through the Arctic Shift archive in
two requests (`aoc-2018-day04-community/scripts/arctic.py`). GitHub was
checked with `gh` for the repos the day 1 to 3 notes found, and for repos
linked from the thread. Below, `MT/<id>` means
`https://www.reddit.com/r/adventofcode/comments/a2xef8/2018_day_4_solutions/<id>/`.
The counts come from keyword matches over the archive, so treat them as
approximate.

## Summary

- **Ordering: sort the text.** The timestamps are ISO 8601, largest unit
  first, so sorting the raw lines as strings puts them in time order; about
  116 code comments sort, most of them the lines before any parsing
  (`sorted(lines)`, `sort dat.txt | awk`, `lines.sort()`). Several said so:
  ElecNinja (MT/eb1xmzs), Nathan340 (MT/eb1yc92), gpit2286, who had dreaded
  writing a date parser in Rust (MT/eb23e9l), knotdjb (MT/eb4mxrd). About 47
  mention a date library (`dateutil`, `datetime`, Rust's `chrono`, Haskell's
  `Data.Time`, Java's `LocalDateTime`), and the top comment of the thread
  is a regret about it: "Wasted way too much time writing the date parser
  ... only to find that sleeping/waking all takes place in the same hour"
  (DynamiteWhatDynamite, MT/eb1zr7y); NeilNjae called `Data.Time` "a bit of
  a nightmare" (MT/eb4qinx). Typed solutions sort parsed records the way we
  do: a derived `Ord` on a time record (TheMuffinMan616, MT/eb20jwd;
  marxist_lemonist, MT/eb40axj; fire1299, MT/eb8ktq0), or Scala's
  `sortBy(_.timestamp)` on the timestamp kept as text
  ([sim642](https://github.com/sim642/adventofcode/blob/master/src/main/scala/eu/sim642/adventofcode2018/Day4.scala)).
  Lysxia's Coq assumes the input was sorted beforehand with the shell's
  `sort`
  ([day04_1.v](https://github.com/Lysxia/advent-of-coq-2018/blob/master/sol/day04_1.v)).
- **The guard on duty: a variable, almost always.** The usual loop keeps
  `guard` and `asleep` in mutable variables and sets them as lines go by
  (jonathan_paulson, #19/#10, MT/eb1wb5a; sciyoshi, #2/#2, MT/eb1w7xy).
  Functional versions carry them through recursion: glguy's `go who`
  ([Day04.hs](https://github.com/glguy/advent2018/blob/master/execs/Day04.hs)),
  ephemient's `schedule'` (MT/eb27u4j), sim642's `parseShifts`, Lysxia's
  `record_sleeps_aux`. Three other ways:
  - Parse the sorted records as a token stream. mstksg's Haskell runs a
    Parsec parser over `(Time, Action)` pairs, not characters: a nap is a
    sleep token then a wake token, a shift is a shift token then
    `many nap`, so the guard is simply in scope and no state is written
    out (MT/eb2576e). Tarmen's Haskell parses the text itself the same way,
    a shift line then `many` naps (MT/eb2f160); his code has no sort, so
    the file must have been sorted beforehand.
  - Fill the guard forward. will_bui's q fills each record's empty guard
    column from the one above (`update id:fills id`, MT/eb20ca9);
    blowjobtransistor's PostgreSQL numbers the shifts with a running count
    of shift records, `sum(...) over (order by dt)`, then groups
    (MT/eb21ixo). Both need no loop.
  - Cut the list at each shift line: TheMuffinMan616 with Haskell's
    `split (keepDelimsL ...)`, which keeps the shift line at the head of its
    piece (MT/eb20jwd), streetster_'s Q with `cut` (MT/eb3fiej).
- **The sleep table: three shapes.**
  - A 60-slot array per guard, about 29 code comments: `[0]*60` in Python,
    Kotlin's `IntArray(60)` (binajohny, MT/eb1zof9), `[i32; 60]` in Rust
    (wzkx, MT/eb27nut), numpy. jayfoad's APL keeps a guards × minutes
    matrix, so part 1 is the argmax of the row sums and part 2 the argmax
    of the whole matrix: `{⍵×f ⍵⌷a}f+/a` and `×/f a` (MT/eb2btjl).
  - A count per (guard, minute) pair, which is ours: jonathan_paulson's
    `CM[(guard, t)] += 1`, HiramAbiff's two-line awk with keys `g","t`
    (MT/eb24n3b), mainhaxor's `Map (Int, Int) Int` (MT/eb27s4p), glguy's
    `cardinality` over a list of `(Guard, Int)`, the same as our
    `Map.counts`.
  - A list of intervals per guard, expanded to minutes only when counting:
    sciyoshi's `(start.minute, end.minute)`, adrian17's Rust (MT/eb2k4p1),
    ephemient, glguy's `(who, t1, t2)` spans. Ours keeps `Nap` intervals
    too, then expands them.
  0rac1e's Perl 6 adds each nap's range to a per-guard `Bag` (a multiset)
  with `⊎`, the multiset union (MT/eb26m6l); sim642 wished Scala had
  multisets, "third day in a row" (MT/eb2aqnk). orgodemir's numpy adds 1 to
  every slot from the sleep minute on and subtracts 1 from the wake minute
  on, `guards[g][mn:] += 1` / `-= 1`, so no loop over the nap's minutes
  (MT/eb2h17z).
- **The maximum.** `max(..., key=...)` and its kin (`maxBy`, `max_by_key`,
  `maximumBy`) in about 34 code comments, or a hand-written argmax
  (jonathan_paulson). mstksg wraps it as a safe `maximumValBy` returning
  `Maybe`, via `NE.nonEmpty`, and chains the steps in a `Maybe` do-block,
  the same shape as our `Abort.toOption` with `.orAbort` (MT/eb2576e).
- **Part 2 reusing part 1.** Several see that with a per-guard minute table,
  part 2 is part 1 with `max` in place of `sum`: p_tseng's Ruby loops over
  `%i(sum max)` (MT/eb2drs1), TheMuffinMan616 has `part1 = solve sum`,
  `part2 = solve maximum`, vash3r sorts guards by `-sum` then by `-max`
  (MT/eb1wu1a), 0rac1e's Perl 6 loops over two functions. Others, like us
  and glguy, count (guard, minute) pairs and take the top pair.
- **Validating the log: few.** marxist_lemonist's Haskell is a State monad
  with mutually recursive `begin`, `sleep` and `wake` states that return
  `False` on any unexpected record (MT/eb40axj); ephemient's Kotlin
  `check`s each transition (MT/eb27yzk); glguy, ephemient's Haskell and
  Lysxia call `error` (in Coq, an `err` extracted to `assert false`) on an
  unexpected sequence. Most code trusts the input; dmalikov's Idris drops
  unparsable lines (`catMaybes`) and stops grouping at the first unexpected
  pattern without saying so
  ([Day04.idr](https://github.com/dmalikov/advent-of-shame-2018/blob/master/src/Day04.idr)).
  Smylers' Perl treats a guard still asleep when the next shift starts as
  waking at minute 60 (MT/eb20k54). ephemient's Haskell handles naps of any
  length, across hours, with `div` and `mod` 60 (MT/eb27u4j).
- **Pitfalls.**
  - Not sorting: the example is in order, the input isn't (scul86,
    MT/eb21cr8; JanneJP, MT/eb2n0nz; TellowKrinkle, who first made his code
    tolerate "falls asleep" twice in a row, MT/eb1yovu).
  - Shifts that start at 23:xx: they misled people into handling sleep
    across midnight (TellowKrinkle; phil_g, MT/eb2on4r; CatpainCalamari's
    `LocalDateTime` hour wraps, MT/eb671n3; peasant-trip reached for
    `timedelta` to fix `23:57`, MT/eb4m9zi). Nobody reported a wrong answer
    from it, as only the guard ID is taken from a shift line. dmalikov's
    Idris writes the assumption into a type: an hour is `H00 | H23`, and
    the parser fails on any other.
  - The wake minute: nearly all use a half-open range (`range(s, t)`,
    `until`, `[a..b-1]`), as we do. alexgand's pandas stores the end as
    `wake - 1` and then takes `end - start` as the nap's length, a minute
    short per nap in part 1's totals (MT/eb2e0py).
  - Counting naps instead of minutes: right on the example, wrong on the
    input (TheFriendlyOwl, MT/eb34u5y).
  - Ties: sebranly thought his part 2 needed `>=` because of a tie, then
    retracted it after another user showed his input had a single maximum
    (MT/eb1ysvq). No one found a real tie; Lysxia's Coq is the only
    solution that reports every tied guard and minute, not one of them.
  - The answer: the top-voted subthread is about forgetting to multiply the
    guard by the minute (throwaway_the_fourth, MT/eb1woib, and ephemient,
    on both parts), or multiplying by the count instead (Portal2Reference,
    MT/eb1y0zg).
- **Proofs: none.** Lysxia's Coq file has no lemmas or theorems: it is
  Coq used as a programming language and extracted to OCaml, parsing with
  OCaml's `Scanf` in an extracted constant (left unverified) and failing
  with `assert false`. dmalikov's Idris has `%default total` but marks the
  parser and both solvers `partial`. alrunner4's Idris repo stops at day 3,
  and jumper149's 2018 repo has days 1, 2 and 10 only. No Lean, Agda,
  Dafny, F*, Isabelle or Idris solution was posted in the thread. The
  nearest thing to checked correctness is mstksg's types: `Finite 60` for
  minutes (integers 0 to 59, from the finite-typelits library) and a
  `newtype Guard`, "just so we don't accidentally mix it up".

## Features, against Stitchwort

| Trick | Where | Stitchwort |
|---|---|---|
| Sort the raw lines as text (ISO timestamps) | most languages | `Ord Text` exists, so `input.lines.sort` works; ours parses first and sorts records by the derived order |
| Date libraries: `dateutil`, `chrono`, `Data.Time`, `LocalDateTime` | Python, Rust, Haskell, Kotlin, Scala | No date or time type in std; not needed here, as only the minute matters |
| `Counter`, `Bag` with `⊎` (multiset union) | Python, Perl 6 | `Map.counts`; `Map.unionWith m n Nat.add` adds two count maps |
| `max(d, key=...)`, `maxBy`, `max_by_key`, `maximumBy` | most languages | `List.maxBy`, `Map.maxBy`, `Map.maxKeyBy`: `Option`, first (smallest key) wins ties |
| Argmax returning every tie | Coq (Lysxia) | None; `maxBy` then a `filter` on the key |
| Parser combinators over a stream of records, not characters | Haskell Parsec (mstksg) | `Parse.run (input: List t)` is generic in the token type, so `Parse.many` over the sorted `List Record` would work; ours now does this: `Parse.one` reads a record of a kind |
| `Finite 60` for minutes, `newtype Guard` | Haskell (mstksg) | `Fin n` exists (positions in a `Vec`); no newtypes: `type GuardId = Nat` is a synonym, so a guard and a minute can be mixed up |
| Fill a column forward (`fills`), running count over a window (`sum() over (order by dt)`) | q (will_bui), PostgreSQL | No `fillForward`; `List.scanLeft` can carry the last guard; ours carries it in `Watch` |
| Split before each shift line, keeping it (`keepDelimsL`, q `cut`) | Haskell, q | `List.splitBy` drops the separators; `List.span` splits once. No split that keeps the delimiter |
| 60-slot array per guard, or a guards × minutes matrix with argmax | Python, Kotlin, Rust, APL, numpy | `Array.replicate 60 0` and `Array.modify`; no 2D arrays and no argmax over an array |
| numpy `a[m:] += 1` / `-= 1` (a running difference) | Python (orgodemir) | No array slicing |
| One solver taking `sum` or `max` for the two parts | Ruby (p_tseng), Haskell (TheMuffinMan616) | Passing `List.sum` or a maximum as an argument works; ours keeps the parts separate |
| State monad for the walk through the log | Haskell (marxist_lemonist) | `Std.State`, with `Std.Emit` for the naps (an earlier version of ours) |
| `check`, `error` on a bad sequence | Kotlin, Haskell, Coq | `Fail` with a message naming the record |
| `re.findall`, `Regex`, `Scanf.sscanf`, `awk -v FS=...` | most languages | `Parse` combinators, no regex or scanf |

## How ours compares

- **Algorithm:** the common one. Part 2 is glguy's and jonathan_paulson's:
  count (guard, minute) pairs and take the largest. Part 1 sums nap lengths
  per guard and then counts that guard's minutes, as sciyoshi and sim642 do.
  Sorting by a derived order on parsed records rather than on raw text
  matches the typed Haskell solutions; text sorting would also work, since
  `Ord Text` exists.
- **The log as data:** ours is now mstksg's token-stream parser, in
  std's `Parse`: `Parse.one` reads a record of a kind, a shift is a
  `BeginsShift` record and `Parse.many` of naps, and the guard is a
  parameter of `nap`, with no state written out. It still rejects every
  bad sequence and checks the midnight hour and naps crossing days, more
  than any solution found (marxist_lemonist and ephemient's Kotlin reject
  bad sequences, but check neither), though most failures now read as the
  parser's "expected a guard waking up" rather than in the puzzle's words.
  Ours went through two earlier shapes: a `foldLeft` through a transition
  function over three states (`Watch.after`, the explicit form of what most
  solutions keep in two variables), then the same walk with `Std.State`
  and `Std.Emit`, marxist_lemonist's State monad in direct style.
- **Pitfalls:** none of the thread's applies. Ours sorts, ranges are
  half-open (`asleep ..< awake`), shift start times are ignored except for
  their order, and the hour and day checks turn any assumption the thread
  worried about (sleep across midnight, a wake on the next day) into a
  failure with a message. Ties are broken towards the smallest guard ID and
  earliest minute, documented on the solvers; Lysxia's report-all-ties is
  the other honest choice.
- **`Option`:** both parts return `None` when nobody slept, where most code
  indexes `[0]` or calls `.unwrap()`, `!!` or `maximumBy` on a possibly
  empty list. mstksg's `Maybe` do-block is the closest; ours reads the same
  in direct style with `Abort`.
- **Missing types:** a guard ID and a minute are both `Nat`, the mix-up
  mstksg's `newtype Guard` and `Finite 60` guard against; Stitchwort has no
  newtype, and `Fin 60` would be heavy for this.
- **Proofs:** none here, or anywhere in the thread. Natural first
  statements: each nap from `reconstructNaps` has `asleep ≤ awake` and
  belongs to the guard whose shift began last before it; and part 2's
  pair has a count at least that of every other (guard, minute) pair. The
  latter needs a lemma std doesn't have yet: that `List.maxBy`'s result
  has a key no smaller than any element's (std has `Map.maxByToList` and
  `Map.maxKeyByMaxBy`, which only relate the functions to each other).
