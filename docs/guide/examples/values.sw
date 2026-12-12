-- Chapter 2: values, definitions, blocks, text and numbers.
import Std (Float, Int, IO, Nat, Rat, SafeNat, Text)

-- begin definitions
def answer: Nat := 42

def double (n: Nat): Nat := n + n

def greeting (name: Text): Text := "Hello, " ++ name ++ "!"

def area (width height: Nat): Nat := width * height
-- end definitions

-- begin docs
--| How many shelves `width` wide fit along a wall, rounded down. A width of 0
--| fits none. For the floor see [`area`].
def shelves (wall width: Nat): Nat := wall / width

test "shelves" := shelves 250 60 == 4 ∧ shelves 250 0 == 0
-- end docs

-- begin blocks
def describe (n: Nat): Text :=
  let half := n / 2
  let parity := if n % 2 == 0 then "even" else "odd"
  "${n} is ${parity}, and half of it is ${half}"
-- end blocks

-- begin if-chain
def grade (score: Nat): Text :=
  if score ≥ 90 then "A"
  else if score ≥ 75 then "B"
  else if score ≥ 50 then "C"
  else "D"
-- end if-chain

-- begin if-line
def describeAll (verbose: Bool) (n: Nat): {IO} () :=
  if verbose then IO.print "describing ${n}"
  IO.print (describe n)
-- end if-line

-- begin let-else
def firstWord (line: Text): Text :=
  let [word, .._] := line.words else "(blank)"
  "starts with ${word}"

test "a word" := firstWord "tea for two" == "starts with tea"
test "no words" := firstWord "  " == "(blank)"
-- end let-else

-- begin leading-operator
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
-- end leading-operator

test "a line may start with an operator" := validBooking 30 12 3 "Ada" && !validBooking 30 12 3 ""

-- begin interpolation
def summary (name: Text) (items: List Nat): Text :=
  "${name} bought ${items.length} items: ${items}, costing ${items.sum}"

test "summary" := summary "Ada" [3, 4] == "Ada bought 2 items: [3, 4], costing 7"
-- end interpolation

-- begin text-block
def example: Text := """
  L68
  L30
    R48
  """

test "a text block" := example == "L68\nL30\n  R48\n"
test "its lines" := example.lines == ["L68", "L30", "  R48"]
-- end text-block

-- begin nat
test "no overflow" := 2 * 1000000000000 * 1000000000000 == 2000000000000000000000000
test "subtraction stops at zero" := 3 - 5 == 0
test "division rounds down" := (7 / 2: Nat) == 3 ∧ 7 % 2 == 1
-- end nat

-- begin int
def balance: Int := 3 - 5

test "Int subtraction" := balance == -2
test "a negative literal is an Int" := -5 + 2 == -3
test "converting" := balance.toNat == 0 ∧ (7: Nat).toInt == 7
test "absolute value" := Int.natAbs balance == 2
-- end int

-- begin division-by-zero
test "dividing by 0" := 7 / 0 == 0 ∧ 7 % 0 == 7

def averageOf (total count: Nat): Nat := total / count

test "the average of nothing" := averageOf 10 0 == 0
-- end division-by-zero

-- begin sqrt
def isGrid (cells: Nat): Bool := Nat.isSquare cells

test "square roots round down" := Nat.sqrt 15 == 3 ∧ Nat.sqrt 16 == 4
test "exact squares" := isGrid 16 ∧ !(isGrid 17)
-- end sqrt

-- begin chars
def initial (name: Text): Char := match name.uncons with
  | Some (first, _) => first
  | None => '?'

test "initial" := initial "Ada" == 'A' ∧ initial "" == '?'

test "digit tests" := '7'.isAsciiDigit ∧ ¬'x'.isAsciiDigit ∧ 'x'.isAsciiLetter ∧ 'Q'.isAsciiUppercase
-- end chars

-- begin float
def celsius (fahrenheit: Float): Float := (fahrenheit - 32.0) * 5.0 / 9.0

test "boiling" := celsius 212.0 == 100.0
test "doubles round" := (0.1 + 0.2: Float) == 0.30000000000000004
-- end float

-- begin rat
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
-- end rat

-- begin safe
def small: Option SafeNat := SafeNat.ofNat 42

test "fits a JS number" := small.isSome
test "too big for a JS number" := (SafeNat.ofNat 9007199254740992).isNone
-- end safe
