-- Chapter 4: functions.
import Std (FieldOf, Function, List, Memo, Nat, Option, Recall, Set, Text)

-- begin lambdas
def increment: Nat → Nat := n => n + 1

def add: Nat → Nat → Nat := a b => a + b

def addTen: Nat → Nat := add 10

test "lambdas" := [1, 2, 3].map (n => n * n) == [1, 4, 9]
test "partial application" := addTen 5 == 15
test "a constructor is a function" := [1, 2].map Some == [Some 1, Some 2]
-- end lambdas

-- begin generics
def twice (f: a → a) (x: a): a := f (f x)

def firstOr (fallback: a): List a → a
  | [] => fallback
  | [x, .._] => x

test "twice" := twice increment 5 == 7
test "a is Text here" := firstOr "none" ["tea", "milk"] == "tea"
-- end generics

-- begin implicit
def pairUp [a b: Type] (x: a) (y: b): (a, b) := (x, y)

test "implicit arguments are inferred" := pairUp 1 "one" == (1, "one")
test "or given by name" := pairUp [b := Text] 1 "one" == (1, "one")
-- end implicit

-- begin implicit-lambda
def pairUpLambda: [a: Type] → [b: Type] → a → b → (a, b) := [a b: Type] (x: a) (y: b) => (x, y)

test "a lambda with implicit parameters" :=
  let flip := [a b: Type] (x: a) (y: b) => (y, x)
  flip 1 "one" == ("one", 1) ∧ pairUpLambda 1 "one" == (1, "one")
-- end implicit-lambda

-- begin named
def clamp (low high value: Nat): Nat :=
  if value < low then low
  else if value > high then high
  else value

test "by position" := clamp 0 10 50 == 10
test "by name, in any order" := clamp (value := 50) (high := 10) (low := 0) == 10
test "leaving some out" := [1, 50, 200].map (clamp (low := 5) (high := 100)) == [5, 50, 100]
-- end named

-- begin named-constructors
type Pair (a: Type) (b: Type) = | MkPair (first: a) (second: b)

test "an empty list of integers" := (Nil [a := Int]).length == 0
test "the type's parameters by name" := MkPair [b := Text] [a := Int] 1 "one" == MkPair (1: Int) "one"
-- end named-constructors

-- begin param-defaults
def price (base: Nat) (quantity: Nat := 1) (discount: Nat := 0): Nat := base * quantity - discount

test "defaults" := price 5 == 5
test "some by name" := price 5 (quantity := 3) == 15
test "any order" := price 5 (discount := 2) (quantity := 3) == 13
test "a call that leaves them out is a function of the rest" := [5, 8].map price == [5, 8]
-- end param-defaults

-- begin dot
type Point = { x: Int, y: Int }

def Point.shift (point: Point) (dx dy: Int): Point := { x = point.x + dx, y = point.y + dy }

def Point.manhattan (point: Point): Nat := point.x.natAbs + point.y.natAbs

def origin: Point := { x = 0, y = 0 }

test "dot notation" := (origin.shift 3 (-4)).manhattan == 7
test "the same call, in full" := Point.manhattan (Point.shift origin 3 (-4)) == 7
-- end dot

-- begin constructor-dot
type Key = | BirthYear | IssueYear

def Key.valid (key: Key) (text: Text): Bool := match key with
  | BirthYear => text.length == 4
  | IssueYear => text.length == 4

test "a constructor takes dot calls" := BirthYear.valid "2002"
-- end constructor-dot

-- begin pipes
def wordLengths (line: Text): List Nat := line |> .split ' ' |> .filter (word => word ≠ "") |> .map .length

test "pipes" := wordLengths "the  quick fox" == [3, 5, 3]
-- end pipes

-- begin pipe-precedence
test "compare a pipeline" := [1, 2, 3, 4] |> List.filter (n => n % 2 == 0) == [2, 4]
test "a pipe after ∧" := wordLengths "" == [] ∧ ["a", "b"] |> .length == 2
-- end pipe-precedence

-- begin composition
def wordCount: Text → Nat := .trim >> .split ' ' >> .length

def wordCountBackwards: Text → Nat := .length ∘ .split ' ' ∘ .trim

test "composition" := wordCount "the quick fox" == 3 ∧ wordCountBackwards "the quick fox" == 3
test "a composite is a function" := ["a b", "c"].map (.split ' ' >> .length) == [2, 1]
-- end composition

-- begin sections
def distances (points: List Point): List Nat := points.map .manhattan

test "a section is a function" := distances [origin, { x = 1, y = -2 }] == [0, 3]
test "with arguments" := ["a,b", "c"].map (.split ',') == [["a", "b"], ["c"]]
test "a section runs to the end of the expression" := ["ab", "", "c"].filter (.length > 1) == ["ab"]
test "an operator section" := [1, 5, 2, 8].filter (> 3) == [5, 8]
test "the argument on the right" := [1, 2].map (10 +) == [11, 12]
test "a bare operator" := [1, 2, 3].foldLeft 0 (+) == 6
-- end sections

-- begin fields
type Pet = { name: Text, legs: Nat }

def column (field: FieldOf Pet a): Text := field.at

def renamed (pet: Pet): Pet := (.name: FieldOf Pet Text).put pet "Rex"

test "a section is the field where one is expected" := column (.name) == "name" ∧ column (.legs) == "legs"
test "a field can replace what it names" := (renamed { name = "Fido", legs = 4 }).name == "Rex"
-- end fields

-- begin local
def sumOfSquares (n: Nat): Nat :=
  def go: Nat → Nat → Nat
    | 0, total => total
    | Succ k, total => go k (total + Succ k * Succ k)
  go n 0

test "local definition" := sumOfSquares 3 == 14
test "named from outside" := sumOfSquares.go 2 0 == 5
-- end local

-- begin local-method
def above (limit: Nat) (xs: List Nat): List Nat :=
  def Nat.isBig (n: Nat): Bool := limit < n
  xs.filter (.isBig)

test "a local method" := above 2 [1, 3, 5] == [3, 5]
test "a local method named from outside" := above.Nat.isBig 2 3
-- end local-method

-- begin clauses
type Reading = | Valid (value: Nat) | Garbled (text: Text) | Missing

def Reading.score: Reading → Nat := match
  | Valid value => value
  | Garbled text => text.length
  | Missing => 0

def valid: Reading → Option Nat := match some | Valid value => value

def isMissing: Reading → Bool := matches | Missing

def sample: List Reading := [Valid 4, Garbled "xx", Missing, Valid 9]

test "a lambda written as its cases" :=
  sample.map (match
    | Valid value => value
    | _ => 0)
    == [4, 0, 0, 9]
test "a definition written as cases" := sample.map Reading.score == [4, 2, 0, 9]
test "keeping what matches" := sample.filterMap valid == [4, 9]
test "inline" := sample.filterMap (match some | Garbled text => text.length) == [2]
test "the first match" := sample.findMap (match some | Valid value => value * 10) == Some 40
test "testing a value" := sample.filter (matches | Valid _ | Missing) == [Valid 4, Missing, Valid 9]
test "a name is tested" := sample.count isMissing == 1

def bigValue: Reading → Option Nat := match some | Valid value if value > 5 => value

test "a condition on a case" := sample.filterMap bigValue == [9]

def isBig: Reading → Bool := matches | Valid value if value > 5

test "a condition alone" := sample.filter isBig == [Valid 9]
-- end clauses

-- begin comprehensions
def grid (height width: Nat): List (Nat, Nat) := [for row in 0 ..< height, column in 0 ..< width => (row, column)]

test "every row, then every column" := grid 2 3 == [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

def byHand (height width: Nat): List (Nat, Nat) :=
  (0 ..< height).flatMap (row => (0 ..< width).map (column => (row, column)))

test "the calls it stands for" := grid 2 3 == byHand 2 3

def diagonalFree (size: Nat): List (Nat, Nat) :=
  [for (row, column) in grid size size, if row != column => (row, column)]

test "a condition" := diagonalFree 2 == [(0, 1), (1, 0)]

def scores (readings: List Reading): List Nat := [for some (Valid value) in readings, let score := value * 10 => score]

test "only the values that match" := scores sample == [40, 90]

def bothEnds (spans: List (Nat, Nat)): List Nat := [for (start, stop) in spans => ..[start, stop]]

test "a spread joins each result in" := bothEnds [(1, 3), (5, 8)] == [1, 3, 5, 8]

def framed (values: List Nat): List Nat := [0, for v in values => v * 10, 99]

test "among other items" := framed [1, 2] == [0, 10, 20, 99]
-- end comprehensions

-- begin let-arrow
def stock: List (Text, Nat) := [("apples", 4), ("pears", 0)]

def prices: List (Text, Nat) := [("apples", 30), ("plums", 50)]

def lookup (table: List (Text, Nat)) (item: Text): Option Nat := table.find (((name, _)) => name == item) |> .map .snd

def valueOf (item: Text): Option Nat :=
  let count <- lookup stock item
  let each <- lookup prices item
  Some (count * each)

test "both found" := valueOf "apples" == Some 120
test "no price" := valueOf "pears" == None

def valueByHand (item: Text): Option Nat :=
  lookup stock item |> .flatMap (count => lookup prices item |> .map (each => count * each))

test "the flatMap and map it stands for" := valueOf "apples" == valueByHand "apples"

def checkedDigit (c: Char): Result Nat Text := c.digitValue.toResult "not a digit: ${c}"

def twoDigits (first second: Char): Result Nat Text :=
  let tens <- checkedDigit first
  let ones <- checkedDigit second
  Ok (tens * 10 + ones)

test "the first error passes on" := twoDigits '4' 'x' == Err "not a digit: x"
-- end let-arrow

-- begin higher-order
def applyAll (functions: List (Nat → Nat)) (start: Nat): Nat := functions.foldLeft start (value f => f value)

test "functions are values" := applyAll [increment, add 10, n => n * 2] 1 == 24
-- end higher-order

-- begin memoise
def slowSquare (n: Nat): Nat := (0 ..< n).foldLeft 0 (total _ => total + n)

def squareOf: Nat → Nat := Function.memoiseOn (0 ..< 10).toSet slowSquare

def squaresBelow (limit: Nat): List Nat := (0 ..< limit).map (i => squareOf (i % 10))

test "a memoised function agrees with the plain one" := squaresBelow 12 == (0 ..< 12).map (i => slowSquare (i % 10))
test "outside the keys it just calls the function" := squareOf 25 == slowSquare 25
-- end memoise

-- begin memo-fix
def pathsStep (cell: (Nat, Nat)): {Recall ((Nat, Nat)) Nat} Nat := match cell with
  | (0, _) | (_, 0) => 1
  | (Succ row, Succ column) => Recall.recall (row, Succ column) + Recall.recall (Succ row, column)

def gridPaths: Option Nat := Memo.fix (depth := 40) pathsStep (18, 18)

test "each cell is worked out once" := gridPaths == Some 9075135300
-- end memo-fix
