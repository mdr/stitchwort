# Statements that say less than they read

Part of the [proving guide](../proving-guide.md), beside
[statements.md](statements.md): that page is how a statement is written,
this one is what it then means.

The kernel checks every proof, so a proved theorem is true. It doesn't
check that the theorem says what you meant. Each statement below checks,
and promises less than it reads. Each has the form to write instead. Every
example was run on 28 December 2026; the files are in
[`docs/reviews/SW-9021-probes/`](../reviews/SW-9021-probes/), and the full
review is [SW-9021-misleading-statements.md](../reviews/SW-9021-misleading-statements.md).

Three habits catch most of them:

- Read the statement aloud with every definition it names unfolded.
- Ask "what is the laziest program this is true of?": one that returns
  nothing, always fails, or gives 0.
- Run `stitchwort audit` on your theorems. If its last line says that some
  were `not searched`, read `--verbose` for those whose search says "not
  applicable" or "inconclusive": they passed, but were never tried.

## 1. "Every result is good", of something that may give no result

```stitchwort
-- Bad: true of a `readAge` that always fails. So is `age < 0`.
def readAge (n: Nat): {Fail} Nat := Fail.fail "not yet"

theorem readAgeSpec ∀ (n: Nat): Effect.Always (age => age < 150) (readAge n) :=
  y => match y with | ()
```

`Effect.Always P (f x)`, `(solved: f x = Ok answer)` and `(parsed: f x =
Some y)` all say "if it answers". `audit` warns when no input it tried got
an answer ("no input made the hypotheses true", "no input made `readAge n`
give a result"). It says nothing when the function answers on a few easy
inputs only, or when the answer depends on what an operation such as
`IO.readLine` gives.

A function that is meant always to fail has a statement that says so, and
isn't warned about: `Effect.Always (_ => Void) (f x)`.

Write the other half beside it: when it answers.

```stitchwort
-- Good: the pair leaves no gap (aoc/src/Aoc/Year2026/Day01/Proofs/Part1.sw).
theorem part1Correct ∀ (ids: List ContainerId) (answer: Nat)
    (solved: Fail.toResult (() => solvePart1 ids) = Ok answer):
    MostCommonThree ids answer

theorem part1Fails ∀ (ids: List ContainerId):
    (∃ (message: Text) => Fail.toResult (() => solvePart1 ids) = Err message)
      ↔ ¬(∃ (answer: Nat) => MostCommonThree ids answer)
```

Where that is too hard for now, add one closed example, which at least
rules out "never":

```stitchwort
theorem ageSmall ∀ (text: Text) (age: Nat) (parsed: parseAge text = Some age): age < 150 := cases

theorem parseAgeExample: parseAge "42" = Some 42 := byComputing
```

## 2. `-` on `Nat` under a `≤` or `<`

`a - b` is 0 whenever `a ≤ b`. An equation that needs exact subtraction is
refused (`arithmetic` says "`Nat` subtraction stops at 0 ... and no fact
says so"). A comparison is not: clamping makes it easier to prove, and
nothing warns.

```stitchwort
-- Bad: reads "within the tolerance of each other". Holds for any `a ≤ b`.
def close (a: Nat) (b: Nat) (tolerance: Nat): Prop := a - b ≤ tolerance

theorem farButClose: close 0 1000000 1 := byDecision

-- Good: with addition, both ways round.
def within (a: Nat) (b: Nat) (tolerance: Nat): Prop := a ≤ b + tolerance ∧ b ≤ a + tolerance

theorem farIsNotWithin: ¬ within 0 1000000 1 := byDecision

-- Good: or take the fact that makes `-` exact.
theorem refund ∀ (balance: Nat) (cost: Nat) (enough: cost ≤ balance): (balance - cost) + cost = balance := arithmetic
```

## 3. Half a specification

"Everything it returns is good" is true of a function that returns
nothing. "The result is sorted" is true of one that returns `[]`.

```stitchwort
-- Bad: `smallOnes` returns nothing.
def smallOnes (xs: List Nat): List Nat := []

theorem smallOnesSmall ∀ (xs: List Nat): ∀ (x ∈ smallOnes xs) => x < 10 := x mem => match mem with | ()
```

`audit` warns of this one, because the result is always empty. It can't
warn once the function returns anything. Say both halves: what is kept is
good, and what is good is kept (for a sort: sorted, and the same items).
At the least, pin the function down with an example:

```stitchwort
-- Good.
def smallOnes (xs: List Nat): List Nat := xs.filter (x => x < 10)

theorem smallOnesSmall ∀ (xs: List Nat) (x: Nat) (kept: x ∈ smallOnes xs): x < 10 :=
  (List.memFilterElim xs (y => y < 10) kept).right.read

theorem smallOnesExample: smallOnes [3, 12, 7] = [3, 7] := byComputing
```

The same goes for a predicate of your own in a statement (`isSorted`,
`Valid`, `Reachable`): the theorem promises exactly what the predicate
says, so a reviewer reads its definition, and an example of something it
*rejects* is worth a line (`farIsNotWithin` above).

## 4. A lowercase name in a pattern is a new variable

```stitchwort
def limit: Nat := 100

-- Bad: `limit` in the pattern is a new name for any number.
def atLimit (n: Option Nat): Bool :=
  match n with
    | Some limit => True
    | _ => False

theorem atLimitAny ∀ (n: Nat): atLimit (Some n) = True := byComputing

-- Good: compare in a condition.
def atLimit (n: Option Nat): Bool :=
  match n with
    | Some m if m == limit => True
    | _ => False

theorem belowIsNotAtLimit: atLimit (Some 7) = False := byComputing
```

`stitchwort lint` gives the hint `L-CONSTANT-PATTERN` in a program or a test
(not in a proof, nor where the name is the whole pattern). A constructor is
safe: a capital never binds, and a misspelt one is `E-UNKNOWN-NAME`.

## 5. `∃` and `∨` take the easiest proof

```stitchwort
-- Bad: reads "n has a divisor". 1 divides everything.
theorem hasDivisor ∀ (n: Nat): ∃ (d: Nat) => n % d = 0 := Witness 1 (Nat.modOne n)

-- Good: say what the witness must be.
def HasProperDivisor (n: Nat): Prop := ∃ (d: Nat) => 1 < d ∧ d < n ∧ n % d = 0

theorem nineHasOne: HasProperDivisor 9 := (3, byDecision, byDecision, byComputing)
```

For "there is a path from the start to the goal", ask whether no steps at
all would do. For `a ∨ b`, read each side alone: if one is always true, the
statement says nothing.

## 6. Conversions and operators that make up a value

Each of these is total by design, and gives a value where the sum has
none. A theorem about the result is then about the made-up value.

| Written | Gives | Write instead |
|---|---|---|
| `x.toNat` for a negative `Int` | `0` | `x.toNatChecked` (an `Option`), or keep the `Int` |
| `n / 0`, on `Nat`, `Int`, `Rat` | `0` | take `(some: d ≠ 0)`, or return an `Option` |
| `n % 0` | `n` | the same |

```stitchwort
-- Bad: reads "the balance never goes below zero". An overdraft became 0.
def balanceAfter (balance: Int) (cost: Int): Nat := (balance - cost).toNat

theorem neverNegative ∀ (balance: Int) (cost: Int): 0 ≤ balanceAfter balance cost := arithmetic

-- Good.
def balanceAfter (balance: Int) (cost: Int): Option Nat := (balance - cost).toNatChecked

theorem overdraftRefused: balanceAfter 5 8 = None := byComputing
```

`L-LITERAL-ZERO-DIVISOR` warns of a written `/ 0` only. A statement that
needs the divisor not to be zero is refused without the fact (`n % d < d`
is `E-AUTO-STUCK`, "can't decide `d ≠ 0`").

## 7. Your own name comes before the library's

```stitchwort
-- Bad: this file's `length`, not the list's. `xs.length` still means the library's.
def length (xs: List Nat): Nat := 0

theorem lengthAppend ∀ (xs: List Nat) (ys: List Nat): length (xs ++ ys) = length xs + length ys :=
  byComputing
```

Nothing warns. Don't give a helper a library function's name.

## 8. Hypotheses that `audit` can't try

`audit` warns when no input it made satisfied the hypotheses. It can only
run hypotheses it can decide. A hypothesis that is itself a `∀`, or a
parameter of a type with no values, isn't tried. The theorem passes, and
the last line counts it: `1 passed (1 not searched: --verbose names it)`.

```stitchwort
-- Passes `audit`, not searched. Nobody can supply `h`.
theorem allSmall ∀ (m: Nat) (h: ∀ (n: Nat) => n < 5): m = 7 :=
  let bad := h 5
  arithmetic
```

Answer the doubt yourself with a witness: a theorem with no parameters
that applies yours to real arguments (docs/syntax.md, "Auditing theorems").

## What is already safe

- A misspelt name in a statement is `E-UNKNOWN-NAME`, or, where names are
  bound automatically (an index, as in `Below cpa n`), a new variable. That
  makes the statement more general than you meant, not less.
- A time bound that leaves out what a function argument costs is refused,
  or warned (`W-COST-UNBOUNDED`). But a constant is computed once, outside
  every `f.time`: a bound on `lookup.time` doesn't count building the table
  it reads (docs/syntax.md, "Time functions").
- `=` and `==` are the strict equality on `Float` and `Text`, and sets built
  in different orders are equal.
