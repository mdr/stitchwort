# Fuel: when it is honest, and when it is partiality in disguise

**Status:** survey and recommendation, 4 Dec 2026 (SW-5961, Opus paper
lane). Nothing is built. Answers Matt's question of 4 Dec: "how often have
we resorted to arbitrary fuel as a way to get around the fact that what we
really want is total functions … When is it cheating and we should probably
use partial? When is it legitimate?"

Labels: **[checked]** read at the `file:line` given, in the worktree at
`07c78e053`; **[cited]** read in the source linked in §5 for this note;
**[inferred]** my reasoning. AoC sites were classified by a read-only
search agent and spot-checked by me (2024 day 17, 2021 day 18, 2020
day 20).

## 0. Summary (one screen)

**Fuel isn't itself the cheat.** A fuel argument turns "run this" into
"run this for at most N steps", which is a different, total function, and
an honest one *if its result says when it gave up*. Matt's Collatz with
fuel 10^100 is fine as long as it returns `Option Nat`: it then means "the
steps, if they are fewer than 10^100", and you can prove things about it
that you can't prove about a `{Partial}` function today. The cheat has two
forms:

1. **A silent fallback.** Fuel runs out and the function returns something
   that looks like an answer: `0`, `[]`, `True`, the state so far.
2. **An unannounced condition.** A theorem that holds only "within the
   fuel", stated as if it were about the real process.

**How often we do it.** Rarely. Of about 70 fuel sites (counting the
formatter's 59 as one pattern), 8 use a guessed constant (3 of them in
tests) and 7 can return a plausible-looking value with nothing but a
comment, or nothing, saying they won't. The rest are legitimate, nearly all
with a proof:

| Area | Sites | Real bound (a) | Measure would do (b) | May not stop (c) | Arbitrary constant (d) | Proved never runs out | Explicit give-up | Silent, unproved |
|---|---|---|---|---|---|---|---|---|
| std | 12 | 6 | 3 | 1 (test) | 2 (1 test) | 7 | 2 (tests) | 2 |
| aoc | 27 | 15 | 6 | 1 | 5 (2 tests) | 16 | 8 | 3 |
| tools/fmt | 59 defs, 1 pattern | 59 | 0 | 0 | 0 | the proved slices | 1 fatal | the rest, input-bounded (§1.3) |
| games | 1 (test) | 1 | 0 | 0 | 0 | 0 | 0 | 1 (comment-argued) |
| examples, guide, bench | 26 defs | — | fixtures | 2 (guide) | 1 (bench) | — | 2 | 1 (bench) |

(AoC's "proved" counts "proved never to run out" (12) and "running out
proved to mean no answer" (4); its "explicit" includes 2 explicit
failures whose bound is argued only in a comment. "Silent, unproved"
includes a bound argued only in a comment. Std's `Random.xorBits`, whose
fuel is the bit width it is specified by, is in no outcome column.)

- **Nobody uses `{Partial}` to dodge proofs, or fuel to dodge `{Partial}`,
  at scale.** `{Partial}` appears in no std, aoc or tools definition, and
  in two of the roguelike's (its game loop and a play-through test)
  [checked]. Fuel is almost always a real bound on the input (a), with a
  proof that it never runs out.
- **The genuinely arbitrary fuels are few, and all in AoC or numerics:**
  1000 rounds for 2020 day 11's seats, 10 000 steps for 2021 day 11's sync,
  1000 reductions for 2021 day 18, the heuristic `(a + 1) × (length + 1)`
  for 2024 day 17's machine, and 64 Newton steps in std's `Float` square
  root.
- **The five worst** (§2): 2024 day 17 part 2 (silent `[]` on running
  out, and its "least A" theorem holds only within its own fuel); std's
  `Float.Model.isqrtFrom 64` (silent, feeds `Float.sqrt`); 2020 day 20's
  arrangement (silent truncation, no completeness theorem); 2021 day 18's
  `steps := 1000` (running out is reported as "no numbers to add"); 2024
  day 15's `gather` (running out looks like a wall, bound argued in a
  comment only).
- **The compiler pushes people towards the bad form.** `E-TERMINATION`'s
  note suggests `{Partial}` or "an extra `fuel: Nat` argument … failing (or
  returning a default) when it runs out", and never mentions `decreasing`
  (`crates/core/src/termination.rs:1161-1164`; the proving guide repeats
  it, `docs/proving-guide.md:1391-1394`) [checked].

**The rules I recommend** (§4): use `decreasing` when a plain measure
exists; use fuel when the bound comes from the input and is proved enough,
or when giving up is part of the answer's type; use `{Partial}` for
programs you only run (a REPL, a game loop, an exploratory simulation);
never pair an arbitrary constant with a silent default. A cap that can't be
justified is named in the theorem that depends on it.

**D questions:** three (§6): adopt the rules, add a lint and reword the
error, and leave partial.md §10.1 (running `{Partial}` code with fuel from
total code) for later.

## 1. The census

### 1.1 What counts

A *fuel site* is a recursive function with an extra `Nat` that shrinks at
every call only to make the recursion structural, whatever it is called:
`fuel`, `budget`, `rounds`, `steps`, `limit`, `depth`. Domain words are
out: 2021 day 7's crab fuel, step counts the puzzle sets ("after 100
steps"), 2024 day 13's 100 presses, 2018 day 6's 10 000 threshold. Of the
~1,350 grep hits for `fuel`, most are in proofs *about* fuel sites (the
formatter's `Follows*` and `ReadBack*` files, std's `Parse/Runs.sw`), not
new sites. A site is counted once with its helpers.

**Kinds.** (a) the fuel comes from a real bound on the input; (b) the fuel
stands for a measure that `decreasing` would state directly; (c) a process
that may genuinely not stop; (d) a constant guessed "big enough".

**Outcomes when it runs out.** Proved unreachable (or proved to mean "no
answer"); an explicit give-up (`None`, `Fail`, an `OutOfFuel` outcome); a
silent value. "Silent but proved unreachable" is fine and common: the arm
exists only for the type checker.

### 1.2 std

| Site | Fuel given | Kind | Runs out | Notes |
|---|---|---|---|---|
| `Nat.divFuel` (`core/Division.sw:12`) | `n` (`:38`) | b | silent `0`, proved enough (`Nat.divFuelBound`, `Nat/Arith.sw:153`) | `arithmetic` reads `n / 0` as `Nat.divFuel n n 0` (`Nat/Arith.sw:163`), so the form is load-bearing |
| `Nat.digitsOnto` (`core/Text.sw:72`) | `n + 1` (`:78`) | b | silent, proved (`Char.digitsOntoValues`, `h: n < f`, `Nat/Digits.sw:496`) | |
| `Float.Model.pow2From` (`Float/Model.sw:16`) | `16` for `k ≤ 65535` (`:30`) | a | falls back to `Nat.pow 2 k`, the exact answer (`pow2FromPow`, `Float/Theory.sw:14`) | fuel only chooses the fast path |
| `Float.Model.bitLengthSlow` (`Float/Model.sw:34`) | `16` for `n ≤ 65535`; `n` otherwise | a | silent `0`, proved (`bitLengthSlowSpec`, `h: n < 2^fuel`) | |
| `Float.Model.isqrtFrom` (`Float/Model.sw:287`) | `64` (`:297`) | d (argued) | **silent**: the current guess; "far beyond the steps needed", comment only | used by `Float.sqrt`; see §2 |
| `Random.xorBits` (`Random/Random.sw:38`) | `64` | a | definitional: the fuel *is* the bit width | not really fuel |
| `Map.Tree.buildFuel` (`Map/Spec.sw:1701`) | `size` | b | silent `Tip`, proved (`buildRest`, `buildBalanced`, `h: n ≤ fuel`) | |
| `Doc.Printer.run`, `Doc.fitsFrom` (`Doc/Print.sw:139`, `:464`) | `3 × doc.size + 3` (`:117`) | a | silent (printer as is; `True`), proved: `printBudgetEnough` (`Doc/Proofs.sw:786`), "any larger budget gives the same text" | the model of an honest fuel |
| `Std.Parse` loops: `manyFrom`, `manyToEndFrom`, `loopFrom`, `findAllFuel`, `operatorsFrom`, `recursiveFuel`, `recursiveWithFuel`, `locatedToEndFrom` (`Parse/Parse.sw:321-759`, `Parse/Tokens.sw:26`) | input left `+ 1` | a | `Parse.fatal` (`recursive`, `loop`) or unreachable, since every round checks that it read something (`loopFromEnough`, `recursiveWithFuelEnough`, `Parse/Runs.sw:1801`, `:1942`) | `decreasing` can't see the bound: it is a run-time fact about an opaque callback (total-parsers.md §1) |
| `Key.allWithin` (`Terminal/Key.sw:174`) | `bytes.length` | a | silent `[]`, comment only ("each key takes at least one byte") | small |
| `Terminal.echoKeys` (`Terminal/Terminal.sw:258`) | `10` in two tests | d | test only | |
| `Stream.Tests.firstWhere` (`Stream/Tests.sw:5`) | test values | c | `None` | test only |

And the measured alternatives already in std: `Graph.searchFrom`,
`Graph.breadthFrom` (`Graph/Search.sw:992`, `:1590`) and
`Nat.iterateUntilStable` (`Nat/Iterate.sw:47`) use `decreasing`, the last
taking the proof that its measure shrinks as an argument.
`Nat.primeOneModPowTwoLimit` (`Mod/PrimesOneMod.sw:122`) is a cap "far too
big to compute", there only to give a search a measure; see §1.6.

### 1.3 tools/fmt

59 definitions take `fuel` (`Syntax/Parser.sw` 32, `Statements.sw` 17,
`DeclParser.sw` 7, `Lexer.sw` 2, `Dump.sw` 1) [checked]. They are one
pattern: every one is given `Parse.mark().left + 1` or `here.left + 1`
(items left), or `links.length + 1`, or `n + 1` for `hexDigits`. So all are
kind (a). Their out-of-fuel arms are silent (`False`, `found.reverse`,
`target`), except one `fatal` (`DeclParser.sw:1159`).

The proofs treat fuel two ways. The two-run `Follows` theorems hold for
*any* fuel, since both runs get the same one. The read-back theorems take
`enough: steps.length < fuel` (`ReadBackRuns.sw:461`, `LexProofs.sw:1210`,
`ParseCarriesLadder.sw:389`), discharged from items left. I didn't check
that every one of the 59 has its "enough" proof; inside the proved slices
they must, and outside them the bound is the input length, so the silent
arms are unreachable by construction even where unproved [inferred].

### 1.4 aoc and the roguelike

27 AoC sites and 1 roguelike site.

| Day | Site | Fuel given | Kind | Runs out |
|---|---|---|---|---|
| 2024 d15 | `firstFree` (`Day15.sw:68`) | `boxes.size + 1` | a | silent, proved (`firstFreeLine`) |
| 2024 d15 | `Warehouse.gather` (`:121`) | `2 × boxes.size + 1` | a | **silent no-move, comment only** (`:136`) |
| 2024 d17 | `Machine.run` / `fuelFor` (`Day17.sw:128`, `:140`) | `(a + 1) × (program.length + 1)` | c | part 1 `Fail "the program didn't halt"`; **part 2 silent `[]`** (`:158`) |
| 2024 d17 | test `finalRegisters` | `1000` | d | `None` (test) |
| 2024 d21 | test `searchFrom` | `200` | d | `None` (test) |
| 2024 d6 | `Lab.patrolFrom`, `Sightlines.loopsFrom` (`Day06.sw:92`, `:135`) | `height × width × 4`, the number of guard states | a | proved to *mean* "the guard loops" (`budgetEnough`, `loopsWithCorrect`) |
| 2024 d24 | `repair` (`Day24.sw:258`) | `4`, the puzzle's four swaps | a | `None` then `orFail`; soundness only |
| 2024 d10 | `trailEnds` (`Day10.sw:57`) | `9`, the climb's length | b | real base case |
| 2021 d11 | `Cavern.cascade` (`Day11.sw:93`) | `cells.length` | a | silent, proved (`flashersStable`) |
| 2021 d11 | `syncLimit` (`:126`) | `10000` | d | `orFail`; `part2None` only covers steps ≤ 10 000 |
| 2021 d18 | `reduce` (`Day18.sw:79`) | `steps := 1000` ("far more steps than any sum of the puzzle's takes") | d | `None`, **reported as "no numbers to add"** (`:31`) |
| 2021 d18 | `number` parser (`:132`) | `line.length` | a | parse failure, comment only |
| 2021 d12 | `routesFrom` (`Day12.sw:129`) | `3 × unvisited + 4` | a | silent, proved (`pathsCorrect`) |
| 2021 d17 | `hitsWithin` (`Day17.sw:85`) | `-2 × target.bottom` | a | silent, proved (`hitLate`) |
| 2020 d19 | `leftAfterWith` (`Day19.sw:93`) | `(length + 1) × rankBound` | a | silent, proved, given `rules.productive`, which `main` never checks |
| 2020 d19 | `Rules.chain` (`:130`) | `numbered.length + 1` | b | silent, harmless (any rank works) |
| 2020 d20 | `rowAfter`, `rowsFrom` (`Day20.sw:140`, `:149`) | `tiles.length` | a | **silent truncation, no proof or argument** |
| 2020 d11 | `Layout.settle` (`Day11.sw:125`) | `roundLimit := 1000` | d | `None` then `orFail`; `part1Exactly` is "iff it settles within `roundLimit`" |
| 2020 d11 | `firstSeat` (`:68`) | `height + width` | a | silent, proved (`seenOccupied`) |
| 2020 d7 | `bagsToDepth` (`Day07.sw:106`) | `rules.length + 1` | a | `Fail "…cycle"`, proved to mean no answer |
| Common | `eliminate` (`Common/Elimination.sw:46`; 2020 d16, d21) | `candidates.length` | a | `None`, comment only |
| 2018 d1 | `findRepeat` | `passes × changes + 1` | a | `None`, proved to mean `NeverRepeats` |
| 2018 d4 | `shiftsRun` (proof only) | — | b | ruled out |
| 2025 d4 | `Grid.rounds` (spec only) | `rollCount` | b | the program uses `decreasing countRolls rows` |
| 2026 d4 | `searchFrom`, `rootFrom` (`Periodicity/Search.sw:14`, `Roots/Roots.sw:31`) | `decreasing searchLimit − multiple`, `decreasing modulus − base` | b | no arm at all (`searchFrom`); `None` proved unreachable (`rootFrom`) |
| rogue | test `explore` (`Tests/Generate.sw:29`) | `rows × columns + 1` | a | silent, comment only (test) |

### 1.5 examples, guide, bench

The 23 example definitions (13 files: `walk*.sw`, `match-as-written*.sw`,
`dot-call-receiver-applied.sw` and others) are checker fixtures: fuel is
the recursion shape under test, quantified in their theorems, and no
answer depends on it. The guide's streams chapter teaches
`firstWhere s p fuel: Option a` (`docs/guide/07-recursion.md:251`), an
honest bounded search on an infinite stream. `bench/compare/pidigits`
gives `6 × count + 100` terms and silently returns fewer digits if that
is too few (`main.sw:11`, `:41`).

### 1.6 The pattern worth copying

2026 day 4 needs a prime `k × size + 1` above a bound. No search bound is
practical, but one *exists*: `searchLimit = (bound + 2)! ^ size + 1`
(`Periodicity/Search.sw:29`). The search carries a proof that a good
multiple lies ahead (`PrimeAhead`) and uses `decreasing searchLimit −
multiple`; the result type is the answer, not an `Option`, and there is no
out-of-fuel arm at all. The limit is never reached or even computed. It is
the Bove–Capretta idea (§5) done with a measure: the termination argument
is a proof, not a guess. 2024 day 6 is the same idea for "run until it
repeats": the budget is the number of guard states, so running out is
*proved* to mean "it loops".

## 2. The worst sites

Arbitrary or unproved fuel, with a silent fallback in code whose answer we
rely on, or a theorem that holds only within the fuel.

1. **2024 day 17, part 2** (`Day17.sw:140-158`). The fuel
   `(a + 1) × (program.length + 1)` is a guess about the program's loop
   shape. Running out makes `outputFor` return `[]`, the same as a program
   that halts with no output. `part2Least` and `part2Complete`
   (`Proofs/Proofs.sw:60`, `:69`) are stated over `outputFor`, so "this is
   the least A" says nothing about an A that halts after more than
   `fuelFor` steps. This is the one theorem in the census that holds only
   given enough fuel without saying so. (Part 1 is honest: it fails with
   "the program didn't halt".)
2. **`Float.Model.isqrtFrom 64`** (`Float/Model.sw:287-298`). Std, so it
   reaches every user of `Float.sqrt`. Running out returns the current
   guess, a plausible wrong root. 64 is very likely ample (Newton from a
   power of two above the root roughly doubles its correct bits each step)
   [inferred], but nothing proves it. And it needs no fuel: the loop
   recurses only when `next < guess`, so `decreasing guess` is the whole
   termination argument.
3. **2020 day 20, `rowsFrom`/`rowAfter`** (`Day20.sw:140-168`). Running
   out, or a neighbour cycle, silently truncates the image; part 2's
   answer depends on it being complete, and no theorem says it is.
4. **2021 day 18, `steps := 1000`** (`Day18.sw:89`). Justified by a
   comment only. Running out gives `None`, which `main` reports as "no
   numbers to add" or "fewer than two numbers": the wrong cause. The proofs
   are sound given `Some`, and `reduceComplete` (`Proofs/Reduce.sw:60`)
   gives only "some budget exists".
5. **2024 day 15, `gather`** (`Day15.sw:121-139`). Running out is the same
   `None` as hitting a wall, so the robot silently stays put; the `2n + 1`
   bound is argued in a comment, and part 2 has no spec theorem that would
   catch a wrong bound.

Runners-up, honest but capped: 2020 day 11's `roundLimit = 1000`
(`part1Exactly` says "within `roundLimit`" in its statement, the honest
way) and 2021 day 11's `syncLimit = 10000` (`part2None` covers only steps
up to the cap). And one not about fuel, found on the way: 2020 day 19's
fuel is proved enough only for `productive` rules, which `main` never
checks.

## 3. Why fuel is so common here

- **It is what `decreasing` compiles to.** `decreasing e` becomes a
  structural helper with a hidden fuel that carries its own proof of being
  enough, and the runtime drops it (well-founded-recursion.md, "the short
  answer"). So (b) sites lose nothing at run time by moving to `decreasing`
  [cited from that note].
- **`{Partial}` code can't be reasoned about.** Stage 1 runs partial code
  only at run time; total code can't observe it, even with fuel
  (partial.md §0, §10.1). A day that wants theorems about a simulation must
  use fuel. That is the legitimate reason for 2024 day 17's fuel, and the
  reason not to "just admit it's partial" there: it would lose its
  theorems.
- **The obstacles that used to force fuel are mostly gone.** `decreasing`
  now sees the facts of a plain `if` and of a `match` on a computed value
  (decreasing-with-hypothesis.md; `examples/accept/decreasing-plain-if.sw`,
  `decreasing-match-fact.sw`). What remains is a decrease that depends on
  the function's own result (2021 day 16) or on an effectful callback
  (`Std.Parse`).
- **The error message suggests fuel with a default** (§0).

## 4. The rules

### 4.1 Which tool

1. **A measure exists that the code's own values show: `decreasing`.**
   The fuel would only restate it (kind b): division by `n`, digits,
   tree building, Newton's falling guess, a cap derived from a proved
   existence (2026 day 4). No out-of-fuel arm, an `unfold` equation for
   proofs, no "enough fuel" lemmas, and no cost at run time.
2. **The bound comes from the input but `decreasing` can't see it:
   fuel.** The number of states, cells or characters left (kind a), when
   the step that consumes them is opaque (a parser callback) or the
   argument is global ("the guard has only so many states"). The fuel is
   computed from the input at the one call site, and its sufficiency is a
   theorem, or the out-of-fuel result is proved to *mean* something (2024
   day 6: "it loops"; 2020 day 7: "there's a cycle").
3. **The process may not stop and we want to prove things about it: fuel
   with an explicit give-up.** Only once we've tried, with real effort, to
   prove that it stops (or that what we're waiting for happens) and
   can't, or know it may not. A finite state space is the first thing to
   try: by pigeonhole the run either finishes or repeats a state within
   the number of states, so it is rule 2, as 2024 day 6 does. Left for
   this rule: a VM running arbitrary programs, Collatz (kind c). The result type says it gave up (`Option`, `Fail`, an
   `OutOfFuel` outcome), and any theorem that depends on the cap says so
   in its statement or name. This is the poor relation of Lean's
   `partial_fixpoint` and Agda's `runFor` (§5), and the only way to get
   partial-correctness theorems in Stitchwort today.
4. **`{Partial}` only when it's needed:** a process meant to go on
   indefinitely (a game loop, a REPL, reading until end of input), or one
   whose termination we can't prove, or that may not terminate, and that
   we want to run anyway (an exploratory Collatz). No fuel, no cap to
   justify.
5. **Never: an arbitrary constant with a silent fallback.** A guessed cap
   is acceptable only with an explicit give-up (rule 3), named as a
   constant with a doc saying why it was chosen, and its error message
   names it ("no sync within 10000 steps", as 2021 day 11 already does).

### 4.2 What running out should return

- **Unreachable and proved:** anything; the arm exists for the type
  checker. Prefer the identity-like value (`found.reverse`, the state) so
  that "more fuel gives the same answer" is easy to prove.
- **Reachable:** an explicit value the caller must handle: `None`,
  `Fail` with a message that names the cap, or a third outcome
  (`OutOfFuel`) when "gave up" differs from "no answer". Never a value of
  the answer's own type.

### 4.3 A lint

A hint-level lint, `L-ARBITRARY-FUEL`, could flag the dangerous shape with
few false positives [inferred]:

- a parameter that the function matches as `Zero`/`Succ` and passes on
  only as its predecessor (a fuel, whatever its name);
- every call from outside the definition gives it a numeric literal, or a
  constant whose body is one (`steps := 1000`), from a non-test
  definition;
- its `Zero` arm neither fails nor returns `None`/`Err`, i.e. its result
  type is not `Option`/`Result`/`{Fail}`, or its `Zero` arm is a value
  of the answer's own type;
- some counting arm can stop early (an `if`, a `match` or a guard).
  Without that the literal is a repeat count, not a cap: 2024 day 10's
  `pathsOf map 9` and `Random.xorBits 64` run the full count by design.

Only calls in the same namespace are seen; a call from another namespace
isn't. (Built as SW-5970, 11 Dec 2026; see `docs/codes/L-ARBITRARY-FUEL.md`.)

Sweeping the built lint over the tree [measured], it fired only on
`Float.Model.pow2From`, which is allowed with the reason `pow2FromPow` (its
proof). `isqrtFrom` was already fixed (SW-5964). `bitLengthSlow 16` does not
fire, since `bitLengthBy` calls it with a computed fuel; `Random.xorBits 64`
does not, since nothing in it stops early. The first draft of this
section expected both to fire [inferred]. Of
the AoC worst cases it would miss those whose fuel is computed (2024
day 17, 2020 day 20, 2024 day 15): those need review, not a lint. The
false positives would be silenced by an attribute, or by the lint
skipping functions with a theorem mentioning them; the first is simpler.
Its value is mainly in stopping new ones, so it is cheap insurance rather
than a fix. Alongside it, the `E-TERMINATION` note should offer
`decreasing` first and drop "or returning a default".

### 4.4 Migration, in order of value

1. **2024 day 17 part 2:** an explicit outcome in `outputFor` and a
   least-A theorem stated over halting runs. Already ticketed as SW-2150
   (onto the loop kit SW-2147, from enough-fuel.md); raise its priority.
2. **`Float.Model.isqrtFrom` to `decreasing guess`** (done, SW-5964, 4 Dec). Std, one function, a
   removed silent arm; small Sonnet lane. Std hashes change.
3. **2020 day 20:** fail when the arrangement doesn't use every tile
   (cheap), or prove completeness.
4. **2021 day 18:** a distinct error that names the cap. Better, a measure
   for snailfish reduction, or the 2026 day 4 pattern if termination can
   be proved; that is research, so only the error now.
5. **2024 day 15 `gather`:** prove the `2n + 1` bound, or make running out
   a failure distinct from a wall. Done (SW-6118): the day searches with
   `InfiniteGraph.reachableAtMost`, and `pushCellsFound` proves the bound.
6. **E-TERMINATION note and proving guide** (§3), plus a line in the
   guide's recursion chapter giving these rules. Done (SW-5963, 4 Dec):
   the note offers `decreasing` first and no longer says "or returning a
   default".
7. **The loop kit, SW-2147, then SW-2149** (2020 day 11, 2021 day 11):
   already designed; it makes rule 3 cheap to follow.
8. **(b) cleanups for readability:** `Nat.digitsOnto`, `Map.Tree.buildFuel`,
   `Key.allWithin`, 2020 day 19's `Rules.chain`, 2024 day 10's
   `trailEnds`. Low value; only with other work in the file. Leave
   `Nat.divFuel`: `arithmetic` reads `/` through it.
9. **2020 day 19:** check `rules.productive` in `main` (`Fail` if not),
   so the fuel proof's premise holds for real input.
10. **The lint** (§4.3) (done, SW-5970, 11 Dec).

## 5. Other systems (short)

- **Lean 4.** `partial def` is an opaque constant: "treated as opaque
  constants by the kernel and are neither unfolded nor reduced", needing
  only an inhabited result type. `partial_fixpoint` defines possibly
  non-terminating functions by their equations and, for `Option`-like
  monads, generates partial-correctness theorems. `termination_by`
  gives well-founded recursion, with `decreasing_by` for the proofs
  [L1]. Partiality is invisible in types.
- **Idris 2.** Totality per definition: `total`, `covering`, `partial`;
  under `%default total` a definition must be total "unless explicitly
  flagged as `partial`". `assert_total` and `assert_smaller` override the
  checker, and "in general, this function should be avoided" [D2].
- **Agda.** `TERMINATING` turns the checker off and "cannot be used in
  `--safe` mode"; `NON_TERMINATING` functions "do not reduce during type
  checking" but run [A1]. The standard library's `Delay` (`now`, `later`)
  has `runFor`, which runs a delayed computation with a step count and
  returns `nothing` when it runs out [A6]: fuel as an *interpretation* of
  an honest partial computation.
- **Rocq.** `Function` with `{measure …}` or `{wf …}` leaves "proofs that
  each recursive call is actually decreasing" as obligations, and
  generates the fixpoint equation and an induction principle [R2]. The
  Bove–Capretta method defines a function by recursion on an inductive
  domain predicate, then proves the predicate for the inputs of interest
  (McBride presents it as one interpretation of a recursive description,
  [C4] §8).
- **F\*.** Divergence is an effect, `Dv`: "a term `e:Dv t` may run
  forever, but if it terminates then the resulting value has type `t`",
  and "no `Tot` term can depend on a `Dv` term" [F2]: Stitchwort's
  `{Partial}`, plus partial correctness.
- **McBride**, "Turing-completeness totally free": fuel (`petrol`) is one
  of several total semantics of a general-recursive description; it "makes
  no promise to deliver a value" [C4].

**The common shape:** every system separates a measure (total, provable),
an honest marker for non-termination (an effect, a pragma, an opaque
constant), and fuel as one way of *running* the marked thing, with the
give-up in the type. Stitchwort has the first two; the third is
partial.md §10.1, which is designed but not built, so today code that
wants theorems writes the fuel by hand (rule 3).

## 6. Decisions for Matt

- **D?a: adopt the rules of §4.1-4.2** (measure first; fuel only from a
  real bound or with an explicit give-up; `{Partial}` for code that is
  only run; never an arbitrary constant with a silent default; a cap named
  in the theorems that need it), written into the guide's recursion
  chapter and the proving guide, with the migration of §4.4 items 1-6 as
  tickets? [rec: yes. It changes 5 places that can give wrong answers
  today, costs a few small Sonnet lanes, and keeps every theorem except
  2024 day 17's, which gets stronger.]
- **D?b: add `L-ARBITRARY-FUEL` as a hint** (§4.3) and reword
  `E-TERMINATION`'s note to offer `decreasing` first and drop "or
  returning a default"? [rec: yes to the rewording, now (it is the
  compiler's own advice, and it currently recommends the bad shape); yes
  to the lint, after the migration, at hint level with an attribute to
  silence it. It catches the constant-cap shape only, so review remains
  the guard for computed fuels.]
- **D?c: running `{Partial}` code with fuel from total code** (partial.md
  §10.1: `runFor n` giving `Option`, and with it "if it finishes, it's
  right" theorems)? This is what would let a VM be written as `{Partial}`
  and still be reasoned about, as Agda and Lean allow. [rec: not now. It
  needs a kernel `step` and a soundness argument the review found hard
  (§10.1 there); the loop kit gives AoC most of the benefit for a few
  Sonnet hours. Revisit if a second simulation day wants theorems the kit
  can't give.]

## Sources

Opened for this note on 4 Dec 2026:

- [L1] Lean language reference, *Recursive Definitions* (partial functions,
  partial fixpoint recursion, well-founded recursion).
  <https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/>
- [D2] Idris 2 tutorial, *Theorem Proving* (totality checking).
  <https://idris2.readthedocs.io/en/latest/tutorial/theorems.html>
- [A1] Agda manual, *Termination Checking*.
  <https://agda.readthedocs.io/en/latest/language/termination-checking.html>
- [A6] agda-stdlib, `Codata/Sized/Delay.agda`.
  <https://github.com/agda/agda-stdlib/blob/master/src/Codata/Sized/Delay.agda>
- [R2] Rocq reference manual, *Functional induction* (`Function`).
  <https://rocq-prover.org/doc/master/refman/using/libraries/funind.html>
- [F2] *Proof-Oriented Programming in F\**, "Divergence, or
  Non-Termination". <https://fstar-lang.org/tutorial/book/part4/part4_div.html>

Cited through partial.md, which read it (not reopened here):

- [C4] C. McBride, *Turing-Completeness Totally Free*, MPC 2015.
  <https://personal.cis.strath.ac.uk/conor.mcbride/TotallyFree.pdf>
