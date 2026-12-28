# Statements that check and say less than they read (SW-9021)

28 December 2026. A paper lane with probes. The idea is from
[SW-9020-rattle.md](../research/SW-9020-rattle.md), section 4, idea 1.

**What this is.** A hunt for theorems that are true, check, and promise less
than a careful reader would think. The kernel checks proofs, so this is where a
silent mistake can still hide (D3682).

**How it was done.** Small probe files, each run, in
[SW-9021-probes/](SW-9021-probes/) (its README lists every result). Then a
sceptical read of real top theorems in `tools/fmt`, `games/rogue`, `aoc/2026`
and the library's `Sql` and `Http`.

**In short.**

- No soundness hole was found. Nothing false checked.
- Thirteen traps check today. Four are warned of by `audit` in their plain
  form. Nine are silent, or silent in a common form.
- The worst is a spec that says "every result is good" of a function that
  never gives a result. Written with `Effect.Always`, nothing warns, and
  `age < 0` checks as easily as `age < 150`.
- Several things I expected to mislead don't. A misspelt name is refused or
  makes the statement stronger. A time that leaves out a callback's cost is
  refused. They are listed at the end, and matter as much.
- One bug turned up on the way: `audit` panics on one of the probes.

Verdict words: **refused** (an error), **warned** (a lint or an `audit`
line says so), **silent** (nothing does).

## The traps, worst first

Ranked by how likely an ordinary author or an agent is to write it, times
how far a reader is misled.

### 1. "Every result is good", of a function that gives no result

Probes: `always-fails.sw`, `fail-result.sw`, `all-fail.sw`.

```stitchwort
def readAge (n: Nat): {Fail} Nat := Fail.fail "not yet"

theorem readAgeSpec ∀ (n: Nat): Effect.Always (age => age < 150) (readAge n) :=
  y => match y with | ()

theorem readAgeAbsurd ∀ (n: Nat): Effect.Always (age => age < 0) (readAge n) :=
  y => match y with | ()
```

- **Reads as:** `readAge` gives an age under 150.
- **Says:** if `readAge` finishes, its result is under 150. It never
  finishes, so the second theorem, "under 0", checks too.
- **Today:** silent in this form. `audit` passes both; `--verbose` says
  `search: inconclusive (ran out of steps)`.
- The same promise as a hypothesis is **warned**:
  `(solved: Fail.toResult (() => solve xs) = Ok answer)` and
  `(parsed: parseAge text = Some age)` both get `audit`'s "no input made the
  hypotheses true ... every one rejected by hypothesis ...".
- The same promise as a `match` inside a definition (`ageOk`, in
  `all-fail.sw`) is silent.
- `audit` only sees the total case. A function that answers on easy inputs
  and fails on every hard one passes.
- **State it properly:** put a second theorem beside the first that says
  when it answers. `part1Fails` in `aoc/2026` Day 1 is the model (next
  section): it fails exactly when no right answer exists. Failing that, one
  closed example (`parseAgeExample: parseAge "42" = Some 42`).
- **How common the shape is** (text search): 116 `…Spec` theorems in the
  library and 30 in `aoc/`; about 445 hypotheses of the form `(solved|parsed|
  found|…: … = Ok …)` or `= Some …` (118 library, 313 `aoc/`, 12 `tools/fmt`,
  2 `games/rogue`). Most have a function that plainly answers. The count
  says how much rides on the shape, not how many are wrong.

### 2. Subtraction on `Nat` that stops at zero

Probe: `sub-nat.sw`.

```stitchwort
def close (a: Nat) (b: Nat) (tolerance: Nat): Prop := a - b ≤ tolerance

theorem farButClose: close 0 1000000 1 := byDecision

theorem discountFits ∀ (price: Nat) (discount: Nat): price - discount ≤ price := arithmetic
```

- **Reads as:** the two numbers are within the tolerance of each other; a
  discount never takes more than the price.
- **Says:** `a` is not more than `tolerance` above `b`. Any `a ≤ b` passes,
  however far apart. The discount statement holds of a discount ten times
  the price.
- **Today:** silent: `check`, `lint` and `audit` say nothing. The decision
  stands (`docs/proposals/subtraction.md`), and it has a good side: an
  *equation* that needs exact subtraction is refused, with the note "`Nat`
  subtraction stops at 0 ... and no fact says so" (`refused.sw`). The cost to
  a reader is in `≤` and `<`, where clamping makes the statement easier, not
  false.
- **State it properly:** with addition, both ways round
  (`a ≤ b + tolerance ∧ b ≤ a + tolerance`), or take `(enough: cost ≤
  balance)`.
- **How common:** theorem headers with ` - ` on the line: 101 library, 19
  `aoc/`, 4 `tools/fmt`, 3 `apps`, 1 `games/rogue`. With a `≤` or `<` after
  the minus: 23 library, 1 `aoc/`, 1 `games/rogue`. The ones I read
  (`Nat.subLe`, `Nat.fuelSub`, `Nat.roundUpLe`) are facts about subtraction
  itself, which is what one expects in the library.

### 3. Half a specification

Probes: `empty-case.sw`, `own-definition.sw`.

```stitchwort
def smallOnes (xs: List Nat): List Nat := []

theorem smallOnesSmall ∀ (xs: List Nat): ∀ (x ∈ smallOnes xs) => x < 10 := x mem => match mem with | ()
```

- **Reads as:** `smallOnes` picks out the small items.
- **Says:** nothing it returns is large. It returns nothing.
- **Today:** this probe is **warned** by `audit` (no `x ∈ smallOnes xs` ever
  held). It is silent as soon as the function returns anything, such as
  one small item, or the input unchanged with a predicate of the author's
  own that is too weak (`isSorted` in `own-definition.sw`, which is `xs.length
  ≥ 0`). "It sorts" with no "and it is the same items" is the classic.
- **State it properly:** say both halves: what is kept is good, and what is
  good is kept. Where the second half is hard, a closed example
  (`smallOnes [3, 12, 7] = [3, 7]`) still rules out the empty answer.
- No lint can find this. Mutants (SW-2056) are the tool that would.

### 4. A name in a pattern that binds, where a constant was meant

Probe: `pattern-binds.sw`.

```stitchwort
def limit: Nat := 100

def overLimit (n: Option Nat): Nat :=
  match n with
    | Some limit => limit + 1
    | None => 0

theorem overLimitSeven: overLimit (Some 7) = 8 := byComputing
```

- **Reads as:** the arm for "exactly the limit".
- **Says:** the arm for any number, which it calls `limit`.
- **Today:** silent when the arm uses the name. When it doesn't
  (`| Some limit => True`), there is the hint `L-UNUSED-PATTERN`, but `check`
  doesn't show hints ("1 lint hint, not shown"), and the hint says "never
  used", not "this hides the constant `limit`". `L-SHADOW` covers locals
  only.
- A misspelt *constructor* is refused (`| Gren =>` is `E-UNKNOWN-NAME`):
  capitals never bind. So the trap is only lowercase constants.
- **State it properly:** compare in a condition, `| Some m if m == limit`.
- **How common:** I couldn't count this by text search.

### 5. `∃` or `∨` met by the easy answer

Probes: `vacuous.sw`, `empty-case.sw`.

```stitchwort
theorem hasDivisor ∀ (n: Nat): ∃ (d: Nat) => n % d = 0 := Witness 1 (Nat.modOne n)

theorem smallOrAny ∀ (n: Nat): n < 10 ∨ n ≥ 0 := Inr arithmetic
```

- **Reads as:** every number has a divisor; a number is small or ...
- **Says:** 1 divides it; the right side is always true.
- **Today:** silent. `audit --verbose` says the search doesn't apply to an
  `∃`.
- A real one is in the next section (`generatedReachable`).
- **State it properly:** say what the witness must be (`1 < d ∧ d < n`), and
  read each side of an `∨` alone.
- **How common:** `∃` in a theorem header: 33 library, 5 `aoc/`, 4
  `tools/fmt`. In a `Prop` definition: 30 library, 157 `aoc/`, 38
  `tools/fmt`, 1 `games/rogue`.

### 6. `Int` to `Nat` that turns negatives into 0

Probe: `int-nat.sw`.

```stitchwort
def balanceAfter (balance: Int) (cost: Int): Nat := (balance - cost).toNat

theorem neverNegative ∀ (balance: Int) (cost: Int): 0 ≤ balanceAfter balance cost := arithmetic

theorem overdraftIsZero: balanceAfter 5 8 = 0 := byComputing
```

- **Reads as:** the balance never goes below zero.
- **Says:** a `Nat` is at least 0. The overdraft was thrown away by `toNat`.
- **Today:** silent.
- **State it properly:** `Int.toNatChecked`, which gives `None` for a
  negative, or keep the `Int` and prove `0 ≤` of it.
- **How common:** `def` or `theorem` lines with `.toNat`: 85 library, 28
  `aoc/`, 6 `tools/fmt`. Many of those are `Text.toNat`, which is an `Option`
  and safe; I didn't separate them.

### 7. Division and remainder by zero

Probe: `division.sw`.

```stitchwort
theorem sharesFit ∀ (total: Nat) (people: Nat): share total people * people ≤ total :=
  Nat.divMulLe total people

def average (xs: List Nat): Nat := xs.sum / xs.length

theorem averageOfNone: average [] = 0 := byComputing
```

- **Reads as:** the shares never exceed the total; an average.
- **Says:** also true with nobody to share with, where each share is 0; the
  average of nothing is 0, a value like any other.
- **Today:** silent for a divisor that is a variable. `L-LITERAL-ZERO-DIVISOR`
  warns only of a written `0`. A statement that *needs* a non-zero divisor is
  refused without one: `n % d < d` gives `E-AUTO-STUCK`, "can't decide `d ≠
  0`", with a counterexample (`refused.sw`).
- This is the decided design (`docs/proposals/total-division.md`). Its cost
  to a reader is small in theorems, since the weak statements are true and
  harmless. It is larger in definitions: `average [] = 0` is a wrong answer
  that later theorems are then about.
- **State it properly:** take `(some: people ≠ 0)`, or return an `Option`.
- **How common:** theorem headers with ` / ` or ` % `: 137 library, 13
  `aoc/`, 4 `apps`, 2 `tools/fmt`.

### 8. The file's own name hides the library's

Probe: `own-name.sw`.

```stitchwort
def length (xs: List Nat): Nat := 0

theorem lengthAppend ∀ (xs: List Nat) (ys: List Nat): length (xs ++ ys) = length xs + length ys :=
  byComputing

theorem dotIsLibrary: ([1, 2, 3]: List Nat).length = 3 ∧ length [1, 2, 3] = 0 := Both byComputing byComputing
```

- **Reads as:** a fact about the length of lists.
- **Says:** a fact about this file's `length`, which is 0. `xs.length` still
  means the library's, so the two spellings in one file differ.
- **Today:** silent. `L-IMPORT-SHADOW` is for a project's `import N (..)`
  only, "not for the library's".
- The same holds one step away: a `∃ (limit: Nat) => n ≤ limit` hides a
  top-level `limit` with no hint (`empty-case.sw`, `underLimit`).
- **State it properly:** don't reuse a library name for something else; a
  reviewer reads the definition of every name a statement uses.
- **How common:** not counted. It needs name resolution, not text search.

### 9. A hypothesis nobody can supply

Probes: `vacuous.sw`, `forall-hypothesis.sw`, `empty-case.sw`.

```stitchwort
theorem between ∀ (n: Nat) (low: n > 10) (high: n < 5): n * n = 7 := arithmetic

theorem allSmall ∀ (m: Nat) (h: ∀ (n: Nat) => n < 5): m = 7 :=
  let bad := h 5
  arithmetic

type Never: Type

theorem anything ∀ (x: Never): 1 = 2 := match x with | ()
```

- **Today:** `between` is **warned** by `audit`, and so is a hypothesis
  hidden in a definition (`Ready xs`, named in the warning). `allSmall` and
  `anything` are silent: the search can't decide a `∀` hypothesis or make a
  value of an empty type. `audit` prints nothing for them and counts them as
  passed; only `--verbose` shows "not applicable" or "inconclusive".
- So "audit passed" covers two different things: searched and fine, and not
  searched.

### 10. A theorem about a copy

Probe: `own-definition.sw`. `mySort` has the theorem; `main` runs
`mySortFast`.

- **Today:** `audit` passes. `audit --coverage` does list `mySortFast` and
  `main` as `untouched`, so the tool exists; it isn't part of the default
  run, and "proved" there means "a statement mentions it", which trap 3
  also satisfies.
- A theorem about an *earlier version* of a function is the same trap over
  time. SW-5440 (pinned statements) and SW-1029 (`audit --base`) are filed
  for it. I didn't probe it.

### 11. A conclusion that repeats a hypothesis

`safeIfSafe` in `vacuous.sw`: `(safe: xs.length < 10): xs.length < 10 :=
safe`. Silent. Rare in that bare form. The form that happens is a long
statement whose conclusion is one of its premises after a definition is
unfolded. `audit --minimal` (SW-1029) is the nearest planned check.

### 12. A time that leaves something out

Probe: `cost.sw`.

```stitchwort
def table: List Nat := squares 1000

def lookup (i: Nat): Nat := table.getOr i 0

theorem lookupCheap: lookup.time 999 = 1001 := byComputing
```

- **Says:** the walk along the list (1001 calls). Building the thousand
  squares is in no `.time`: "a constant is computed once ... and computing
  it is outside every `f.time`" (`docs/syntax.md`, "Time functions").
- **Today:** silent, and documented. A reader of `lookup.time ∈ O(n)` who
  doesn't know the rule will think the program's cost is bounded.
- An `Array` native's time is trusted, not proved, which the same section
  says.

### 13. An `if` in a statement whose interesting branch is empty; a scripted world

- `guarded` in `empty-case.sw`: `if n < 0 then n * n = 7 else True`. Checks
  by `byComputing`; `audit` passes it. The only word from the tools is a hint
  about writing `Unit` for `True`.
- `scripted-world.sw`: a test under `IO.simulate ["Ada"]` says what the
  program does with that input. Nothing misleads here beyond what any test
  does; it is on the list because theorems are stated the same way (below).

## Real theorems, read as a sceptic

About twenty, read with their docs. None is false or dishonest. Four
promise less than a quick reader would take from the name; one is a model
of the fix for trap 1.

**`generatedReachable`** (`games/rogue/src/Rogue/Proofs/Generated.sw:138`):

```stitchwort
theorem generatedReachable ∀ (seed depth: Nat): GoalReachable (withSeed seed (() => generateLevel depth)).level
```

with `GoalReachable level := Reachable level level.start level.goal` and
`Reachable level origin target := exists (moves: List Direction) => Walk
level origin moves target` (`Reach.sw:265`, `:284`). A level whose goal is on
its start meets this with no moves (trap 5). That the two differ is a
*test* (`Tests/Generate.sw:65`, `plans.all (plan => plan.level.start ≠
plan.level.goal ∧ …)`), not a theorem. It also says nothing of monsters:
"reachable" is through walls only. The name and doc don't claim more, but
"every generated level can be finished" is what a reader takes away.

**`turnValid`, `arrowWalks`, `turnEnd`** (`games/rogue/src/Rogue/Proofs/Loop.sw:29-50`):

```stitchwort
theorem turnValid ∀ (seed: Nat) (state: State)
    (valid: Valid state) (keys: List Key):
    Valid (Terminal.simulate keys (() => withSeed seed (() => playTurn state))).snd
```

These are about a turn under `Terminal.simulate` and `withSeed`. The file
says so ("in the real turn under the test handlers"). What they leave
open: that the real terminal handler behaves as the scripted one. In
`turnEnd`, no keys left means the turn resolves `Quit`; whether a real
terminal at end of input does the same isn't stated anywhere I found.

**`part1Correct`** (`aoc/src/Aoc/Year2026/Day01/Proofs/Part1.sw:12`) has
the shape of trap 1, and is the model of how to close it:

```stitchwort
theorem part1Correct ∀ (ids: List ContainerId) (answer: Nat)
    (solved: Fail.toResult (() => solvePart1 ids) = Ok answer):
    MostCommonThree ids answer

theorem part1Fails ∀ (ids: List ContainerId):
    (∃ (message: Text) => Fail.toResult (() => solvePart1 ids) = Err message)
      ↔ ¬(∃ (answer: Nat) => MostCommonThree ids answer)
```

The first alone would say "if it answers, the answer is right". The second
says it fails exactly when there is no right answer. Together they leave
no gap. Day 2 and Day 5 state equations or an `∃` with `↔`
(`part1Correct ∀ (program: Program): solvePart1 program = simulateRobot
(position := 0) program`), and have none either.

**`formatKeepsProgram1`** (`tools/fmt/src/Fmt/TopStatements.sw:378`):

```stitchwort
theorem formatKeepsProgram1 ∀ (source out: Text)
    (formats: formatWithin1 source = Ok out):
    ∃ (before after: SourceFile) => parse1 source = Ok before
      ∧ parse1 out = Ok after
      ∧ after = before.tidy1.calmTop
      ∧ after.meaning = before.meaning
```

Sound as stated, and the best-guarded of the lot: `formatAccepts1` says
which sources are accepted, so "if it formats" isn't empty, and
`inGrammar1` has closed examples. Two things a reader should know. "The
program" is `meaning`, the formatter's own tree with comments blanked
("`meaning`, which reads no comment"), so this theorem alone doesn't say
comments are kept. And both parses are `parse1`, the self-hosted parser, so
it says nothing of what the Rust compiler reads. Both are stated in the
docs; neither is in the name.

**`Http.Call.postOnce`** (`crates/elab/src/std/Http/RateLimit.sw:142`):

```stitchwort
theorem Http.Call.postOnce ∀ (call: Http.Call) (response: Http.Response)
    (post: call.request.method = Post)
    (other: response.status.code < 400 ∨ 500 ≤ response.status.code):
    call.mayRepeat response = False
```

The name says "a POST is sent once". The statement is about what follows
an answer that isn't a 4xx. After a 4xx the rule decides, and with no
answer at all (a dropped connection) the theorem says nothing. The doc is
exact ("after an answer that isn't a 4xx"); the name is wider.

Read and found to say what they claim: `formatIdempotent1`,
`formatAccepts1`, `replayValid`, `replaySound`, `newGameSound`,
`resolveValid`, `part1Correct` and `part2Correct` of Days 1, 2 and 5,
`furthestBound`, `Sql.Way.pickedPerm`, `Sql.Way.arrangeEvery`,
`Sql.Query.fetchEvery`, `Sql.Table.foundOne`, `Http.Header.parseGives`,
`Http.Request.withBearerCarries`. `Sql.Table.alikeByIs` is a model: its doc
names its own empty case ("That holds of `x = None` too: none is kept
then").

`apps/whereabouts` has 181 theorems; I didn't read them.

## What I tried that did not mislead

- **A misspelt name in a statement.** In a value position it is refused:
  `retries n ≤ maxRetrys` is `E-UNKNOWN-NAME`, "did you mean `maxRetries`?"
  (`auto-bound.sw`). In an index position it is bound automatically:
  `(h: Below cpa n): Below cpa n` checks with `cpa` a new variable
  (`auto-bound-index.sw`). But a new variable makes the statement *more*
  general, so it implies the one meant, and usually can't be proved at all.
  It only checks where the proof never needed the constant. SW-8983 would
  bind more names this way; by the same argument that is safe for meaning,
  and costs only the "did you mean" message.
- **A misspelt constructor in a pattern** is refused.
- **A time that ignores what a callback costs** is refused: `applyAll.time
  (k => k + 1) xs ≤ …` is `E-TYPE-MISMATCH`, "still waiting for `fTime`"
  (`cost.sw`). `W-COST-UNBOUNDED` covers the bound form.
- **Hypotheses that contradict each other**, where they can be run:
  `audit` warns, and names the hypothesis.
- **Equality on a type that hides its shape.** Two sets built in different
  orders are equal, by `=` and by `==` (`hidden-equality.sw`). `Float`'s
  `==` is "the same double": stricter than IEEE on the zeros, and one NaN
  equals itself; documented. Two texts that print alike with different code
  points are not equal (`text-equality.sw`). In each case equality is the
  strict one, so a proved `=` says at least what it reads.
- **A law met emptily.** `Ord`'s laws include `compare x y = Equal → x = y`,
  so an instance that calls everything equal isn't lawful. I checked only
  `Ord`, by reading it.
- **Functions with a made-up default.** `List.head`, `last`, `maximum`,
  `minimum` and `Text.toNat` return an `Option` (read, not run). The
  defaults that exist are written at the call (`getOr 0`, `headOr`).
- **Equations that need exact subtraction or a non-zero divisor** are
  refused, with a counterexample and a note that names the cause
  (`refused.sw`).

## A bug found on the way

`stitchwort audit search-panic.sw` panics: `[E-INTERNAL] ... the
counterexample search of theorem Probe.readAgeSpec panicked: attempt to
calculate the remainder with a divisor of zero`
(`crates/elab/src/counterexample/inputs.rs:191`). It needs an
`Effect.Always` statement about a function that always fails *and* a `Text`
parameter; with a `Nat` parameter the search is "inconclusive" instead. With
the proof left as `?`, plain `check` panics the same way. Not a soundness
matter: the kernel had already checked the theorem.

## Not settled

- Statements about `opaque` and abstract definitions, quotients other than
  `Set`, and handlers other than `Fail`'s: not probed.
- Laws on interfaces other than `Ord`.
- How often trap 4 (pattern binds a constant's name) and trap 8 (own name
  hides the library's) occur: both need name resolution to count.
- How many theorems `audit` passes without having searched (trap 9): it
  needs an `audit --verbose` of each project, which this lane may not run.
- `apps/whereabouts`: unread.
