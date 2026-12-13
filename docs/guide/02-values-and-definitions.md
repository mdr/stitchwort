# 2. Values and definitions

## Definitions

Everything at the top level of a file is a declaration, and the most common one is `def`. A definition has a name, parameters in brackets, a type after the colon, and a body after `:=`:

<!-- snippet: values.sw#definitions -->
```stitchwort
def answer: Nat := 42

def double (n: Nat): Nat := n + n

def greeting (name: Text): Text := "Hello, " ++ name ++ "!"

def area (width height: Nat): Nat := width * height
```

Parameters of the same type can share brackets: `(width height: Nat)` is shorthand for `(width: Nat) (height: Nat)`, and means exactly the same, wherever parameters are written. Each name gets its own copy of the type, so a `_` in it (a type left for the compiler to work out) can come out differently for each name.

The house style is `name: Type`, with no space before the colon, as in Scala and TypeScript. A declaration starts in column 0, and every line that continues it is indented. `--` starts a comment that runs to the end of the line.

There are no statements and no mutation. A definition is a value, and calling a function computes a new value from its arguments. `=` is only equality (a proposition, used in theorems), and `:=` gives a definition or a `let` its value.

## Documentation

A comment line that starts `--|` documents the declaration below it. The compiler ignores it, and tools show it: the language server on hover, `stitchwort search` as a one-line summary (the first sentence), and `stitchwort doc NAME`, which also prints the declaration's header, the tests named after it as examples, and the theorems about it:

<!-- snippet: values.sw#docs -->
```stitchwort
--| How many shelves `width` wide fit along a wall, rounded down. A width of 0
--| fits none. For the floor see [`area`].
def shelves (wall width: Nat): Nat := wall / width

test "shelves" := shelves 250 60 == 4 ∧ shelves 250 0 == 0
```

<!-- output: doc shelves values.sw --theorems 0 -->
```text
Main.shelves  definition
  def shelves (wall width: Nat): Nat
  values.sw:17  (import Main (shelves))

  How many shelves `width` wide fit along a wall, rounded down. A width of 0
  fits none. For the floor see `area`.

Examples:
  test "shelves" := shelves 250 60 == 4 ∧ shelves 250 0 == 0     values.sw:19
```

A doc says what the name and the type can't: an edge case, a unit, what a `None` means, why. ``[`area`]`` links to another declaration, and the compiler warns (`W-DOC-LINK`) if it names nothing. A plain `--` comment is a note for whoever edits the code, and no tool shows it. Most declarations in application code need no doc, while the standard library documents all of its API, so `stitchwort doc List.filterMap` is often quicker than reading the source ([chapter 6](06-namespaces-and-library.md#the-standard-library)). The rules are in [syntax.md](../syntax.md#doc-comments).

## Blocks

A body that starts on a new line is a **block**. Each line at the block's indentation is one step: `let x := e` names a value for the lines after it, and the last line is the result:

<!-- snippet: values.sw#blocks -->
```stitchwort
def describe (n: Nat): Text :=
  let half := n / 2
  let parity := if n % 2 == 0 then "even" else "odd"
  "${n} is ${parity}, and half of it is ${half}"
```

`if` is an expression with both branches, like Scala's `if` or TypeScript's `?:`. The one place an `if` may leave out its `else` is a line of a block with more lines after it: there it does its branch only when the condition holds, and then carries on with the lines below either way, as an `if` statement does in most languages. The branch is then a step, such as printing (`IO` is in [chapter 8](08-abilities.md)):

<!-- snippet: values.sw#if-line -->
```stitchwort
def describeAll (verbose: Bool) (n: Nat): {IO} () :=
  if verbose then IO.print "describing ${n}"
  IO.print (describe n)
```

A branch that gives a value, such as `if n == 0 then "zero"`, still needs its `else`: without one, the lines below would run after it anyway. A branch that never comes back, such as failing, is different; [chapter 8](08-abilities.md#failing-fail-and-abort) shows how such a line leaves the block, and what the lines below then know.

A `let` line has the same kind of way out. Its name may be a pattern that takes the value apart ([chapter 3](03-data.md#patterns)), and a pattern that may not match, such as a list with at least one item, says after `else` what the block gives when it doesn't. Below the line, the pattern's names are bound:

<!-- snippet: values.sw#let-else -->
```stitchwort
def firstWord (line: Text): Text :=
  let [word, .._] := line.words else "(blank)"
  "starts with ${word}"

test "a word" := firstWord "tea for two" == "starts with tea"
test "no words" := firstWord "  " == "(blank)"
```

It is the `match` with the pattern's case first and `_ => "(blank)"` second, written flat. The `else` may also fail instead of giving a value ([chapter 8](08-abilities.md#failing-fail-and-abort)). Where a `match` has a pattern first whose result is itself a block or another `match`, and `_ => …` second, a hint, `let-else`, suggests the flat form, so a ladder of such matches stops indenting a level for each.

A chain of `else if`s goes one clause a line, and the formatter always lays it out that way; a plain `if … then … else …` stays on one line when it fits:

<!-- snippet: values.sw#if-chain -->
```stitchwort
def grade (score: Nat): Text :=
  if score ≥ 90 then "A"
  else if score ≥ 75 then "B"
  else if score ≥ 50 then "C"
  else "D"
```

A long condition can be split before an operator instead of after it: a line that starts with an infix operator (`&&` or `∧`, `||` or `∨`, `->`, `<->`, `=`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `+`, `++`, `*`, `/`, `%`, `!in`) continues the line above, whether it is indented further or lines up with the block. `-` and `!` can start an expression, so a line starting with either, at the block's column, is a new step. A condition too long for one line is laid out that way by the formatter, one operator at the start of each line:

<!-- snippet: values.sw#leading-operator -->
```stitchwort
def validBooking (age seat row: Nat) (name: Text): Bool :=
  18 <= age
    && age <= 120
    && 1 <= seat
    && seat <= 60
    && 1 <= row
    && row <= 40
    && name.length >= 1
    && name.length <= 50
    && name != "Admin"
```

`if` takes a `Bool`, or a statement the compiler can decide, such as `score >= 90`. The difference matters for proofs and is explained in [chapter 10](10-proofs.md); in ordinary code you can use comparisons as conditions without thinking about it.

Comparisons chain, as in mathematics: `if 90 <= score <= 100` is `90 <= score && score <= 100`, and `0 <= i < n` says that `i` is a valid index. `<` and `<=` chain together, as do `>` and `>=` (`hi >= x > lo`), for any number of links. A middle that is a call, as in `1 <= digits.length <= 3`, is computed once, and the later links are only tested if the earlier ones hold. Chains that mix directions (`a < b > c`), or use `=`, `==`, `!=` or `in`, are an error (`E-COMPARISON-CHAIN`) that says what to write instead.

## Text

`Text` is a sequence of Unicode characters, written in double quotes. `++` joins two texts (and two lists). Inside a text literal, `${e}` inserts the value of any expression whose type has a `Show` instance, which every type you declare gets automatically ([chapter 5](05-interfaces.md)):

<!-- snippet: values.sw#interpolation -->
```stitchwort
def summary (name: Text) (items: List Nat): Text :=
  "${name} bought ${items.length} items: ${items}, costing ${items.sum}"

test "summary" := summary "Ada" [3, 4] == "Ada bought 2 items: [3, 4], costing 7"
```

A text over several lines is written between `"""` and `"""`. The text starts on the line after the opening quotes, and the indentation common to all lines is removed, so the literal can be indented with the code around it. This is how puzzle inputs and test data are usually written:

<!-- snippet: values.sw#text-block -->
```stitchwort
def example: Text := """
  L68
  L30
    R48
  """

test "a text block" := example == "L68\nL30\n  R48\n"
test "its lines" := example.lines == ["L68", "L30", "  R48"]
```

A closing `"""` on its own line leaves a newline after the last line. `Text.lines` ignores a final newline, so `example.lines` has three lines.

A `Char` is one Unicode character, written in single quotes: `'A'`, `'\n'`. `Text.uncons` splits a text into its first character and the rest, if there is one:

<!-- snippet: values.sw#chars -->
```stitchwort
def initial (name: Text): Char := match name.uncons with
  | Some (first, _) => first
  | None => '?'

test "initial" := initial "Ada" == 'A' ∧ initial "" == '?'

test "digit tests" := '7'.isAsciiDigit ∧ ¬'x'.isAsciiDigit ∧ 'x'.isAsciiLetter ∧ 'Q'.isAsciiUppercase
```

To classify a character, use the tests `isAsciiDigit`, `isAsciiLetter`, `isAsciiLowercase`, `isAsciiUppercase`, `isAsciiAlphanumeric` and `isAsciiSpace`, which look only at the character's code. `Char.digitValue` is the one to use when you want a digit's number (`'7'.digitValue` is `Some 7`).

`Some` and `None` are the two cases of `Option`, Stitchwort's way of saying a value may be missing ([chapter 3](03-data.md)). There is no `null`.

## Numbers

`Nat` is the natural numbers: 0, 1, 2 and so on, with no upper limit. Arithmetic never overflows. Subtraction stops at zero, and `/` and `%` round down:

<!-- snippet: values.sw#nat -->
```stitchwort
test "no overflow" := 2 * 1000000000000 * 1000000000000 == 2000000000000000000000000
test "subtraction stops at zero" := 3 - 5 == 0
test "division rounds down" := (7 / 2: Nat) == 3 ∧ 7 % 2 == 1
```

`(7 / 2: Nat)` says which division is meant. Written bare, a division of two numerals that doesn't come out even gets a warning, since at `Rat` (see [other number types](#other-number-types)) `7 / 2` is three and a half.

`Int` is the integers, also unbounded. A literal is a `Nat` unless something says otherwise: the expected type, an `Int` operand, or a minus sign. There is no implicit conversion between the two:

<!-- snippet: values.sw#int -->
```stitchwort
def balance: Int := 3 - 5

test "Int subtraction" := balance == -2
test "a negative literal is an Int" := -5 + 2 == -3
test "converting" := balance.toNat == 0 ∧ (7: Nat).toInt == 7
test "absolute value" := Int.natAbs balance == 2
```

`n.toInt` converts a `Nat` to an `Int`, `i.toNat` the other way (negative numbers become 0), and `Int.natAbs` gives the absolute value as a `Nat`.

### Dividing by zero

`/` and `%` always give an answer. Dividing by 0 gives 0, and the remainder is then the number itself: `7 / 0` is 0 and `7 % 0` is 7, as in Lean, Rocq and Isabelle. With those values `n = (n / d) * d + n % d` holds for every `d`, 0 included. `Int`'s divisions do the same.

<!-- snippet: values.sw#division-by-zero -->
```stitchwort
test "dividing by 0" := 7 / 0 == 0 ∧ 7 % 0 == 7

def averageOf (total count: Nat): Nat := total / count

test "the average of nothing" := averageOf 10 0 == 0
```

Where 0 should mean something else, say so with an `if` or a guard, as `share` does in [chapter 3](03-data.md#conditions-on-cases). A claim about the result is a different matter: `x % d < d` holds only when `d` isn't 0, so the lemma that says it, `Nat.modLt`, asks for that fact, and a proof using it has to have the fact at hand ([chapter 10](10-proofs.md)). The usual way is a condition written as a statement, `if d != 0` or `if d = 0` (one `=`: equality as a statement): each branch then knows which way it went. A `Bool` test, `if d == 0`, computes `True` or `False` but tells the compiler nothing about `d`.

### Square roots

`Nat.sqrt n` is the square root rounded down, the largest `r` with `r * r <= n`, and `Nat.isSquare n` says whether `n` is exactly some `k * k`. Both cost about log2 `n` squarings. std proves `Nat.sqrtSquareLe` and `Nat.ltSqrtSucc` (`Nat.sqrt n` squared is at most `n`, which is below the square of the next number), that those two facts pin the root down (`Nat.sqrtUnique`), `Nat.sqrt (k * k) = k`, and `Nat.isSquareIff`.

<!-- snippet: values.sw#sqrt -->
```stitchwort
def isGrid (cells: Nat): Bool := Nat.isSquare cells

test "square roots round down" := Nat.sqrt 15 == 3 ∧ Nat.sqrt 16 == 4
test "exact squares" := isGrid 16 ∧ !(isGrid 17)
```

### Other number types

`Float` is a 64-bit IEEE 754 double, the same as a JavaScript `number`. Say `Float` to get one: a literal with a decimal point is a `Float` wherever a `Float` is expected or in sight (a parameter, a field, the other operand), but with nothing saying its type it is an exact `Rat` (below), so a test about doubles writes `(0.1: Float)`. `Float` never mixes with `Nat` or `Int`:

<!-- snippet: values.sw#float -->
```stitchwort
def celsius (fahrenheit: Float): Float := (fahrenheit - 32.0) * 5.0 / 9.0

test "boiling" := celsius 212.0 == 100.0
test "doubles round" := (0.1 + 0.2: Float) == 0.30000000000000004
```

`Rat` is exact fractions, for arithmetic that must not round. Where a `Rat` is expected, a numeral is that number, a decimal is that fraction exactly (`0.1` is one tenth, not the nearest double), and `/` divides exactly, so `1 / 2` is a half. A decimal waits for its type like a whole number does, so a decimal next to a `Rat` operand is a `Rat` too, also one in a `let` used later with a `Rat`. With nothing in the definition saying the type, a whole numeral is a `Nat` and a decimal is a `Rat`, so `0.1 + 0.2 == 0.3` holds; `1 / 2` has no decimal, so it is `Nat` division (it's 0): write `(1 / 2: Rat)` there. Like `Float`, `Rat` never mixes with `Nat` or `Int`: `n.toRat` converts. Dividing a `Rat` by 0 gives 0, as for `Nat`, and there is no `%`:

<!-- snippet: values.sw#rat -->
```stitchwort
def price: Rat := 2.50

def third (x: Rat): Rat := x / 3

def withTip (bill: Rat): Rat :=
  let tip := 0.15
  bill + bill * tip

test "exact tenths" := 0.1 + 0.2 == 0.3
test "fractions" := 1 / 2 + third 1 == (5 / 6: Rat)
test "a decimal beside a Rat" := price + 0.25 == 2.75
test "a decimal in a let" := withTip 20 == 23
test "no implicit conversion" := (2: Nat).toRat * price == 5
```

`SafeNat` and `SafeInt` are whole numbers that fit a JavaScript `number` exactly (up to 2^53 - 1 in size). They exist for the JavaScript boundary ([chapter 11](11-running-and-shipping.md)); compute with `Nat` and `Int`, and convert when a value crosses:

<!-- snippet: values.sw#safe -->
```stitchwort
def small: Option SafeNat := SafeNat.ofNat 42

test "fits a JS number" := small.isSome
test "too big for a JS number" := (SafeNat.ofNat 9007199254740992).isNone
```

Two more number types appear later: `Fin n`, the numbers below `n`, used as positions in a vector of length `n`, and `Mod n`, the numbers below `n` where `+` and `*` wrap around, as on a clock. Both are in [syntax.md](../syntax.md#numbers). A numeral where a `Mod n` is expected is that number, wrapped: `(3: Mod 7)`, `x * 2 + 1` for `x: Mod 7`, and `(-1: Mod 7)` is 6. The same goes for any type with a `CommutativeRing` instance, your own included ([chapter 5](05-interfaces.md)), so generic code over a ring writes `2 * x`.
