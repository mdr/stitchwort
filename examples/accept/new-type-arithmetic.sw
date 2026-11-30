-- `type T = new B with arithmetic` (docs/proposals/microtypes-2.md §4 (b),
-- D3832): a quantity. Two of them add, subtract and take a remainder to
-- another; a plain number scales one; one divided by another is a plain
-- number; and an `Add` instance sums lists of them. Each operation is the
-- base's on the values, so `byComputing` and `arithmetic` see through it.

import Std (Float, Int, List, Nat)

type Seconds = new Nat with arithmetic
type Metres = new Int with literals, arithmetic
type Km = new Float with arithmetic, literals

def a: Seconds := Seconds 90
def b: Seconds := Seconds 30
def k: Nat := 3

def total: Seconds := a + b
def left: Seconds := b - a
def tripled: Seconds := k * a
def doubled: Seconds := a * 2
def halved: Seconds := a / 2
def ratio: Nat := a / b
def rest: Seconds := a % Seconds 40
def mixed: Seconds := 2 * (a + b) - b / 3

def up: Metres := 5
def down: Metres := -up
def climb: Metres := up + 10 - 4 * up

def far: Km := 2.5
def further: Km := far * 2.0 + 1.5
def back: Km := -far
def legs: Float := further / far

def laps: List Seconds := [a, b, Seconds 15]

-- A group whose type is known only later, from the call after it.
def gap: Seconds :=
  let minus := (x y => x - y)
  minus a b
def worn: Seconds := laps.foldLeft (Seconds 200) (acc x => acc - x / 3)

test "add and subtract" := total == Seconds 120 && left == Seconds 0
test "scale" := tripled == Seconds 270 && doubled == Seconds 180 && halved == Seconds 45
test "divide and remainder" := ratio == 3 && rest == Seconds 10
test "mixed chain" := mixed == Seconds 230
test "negate" := down == Metres (-5) && climb == Metres (-5)
test "floats" := further.value == 6.5 && back.value == -2.5 && legs == 2.6
test "a range" := (b ..< b + Seconds 3) == [Seconds 30, Seconds 31, Seconds 32]
test "typed later" := gap == Seconds 60 && worn == Seconds 155
test "compare" := b < a && a + b > a && a / b < 4
test "sum" := laps.sum == Seconds 135 && laps.sumBy (x => x * 2) == Seconds 270
test "zero" := (Add.zero: Seconds) == Seconds 0 && ([]: List Seconds).sum == Seconds 0

theorem valueOfSum ∀ (x y: Seconds): (x + y).value = x.value + y.value := byComputing
theorem sumComm ∀ (x y: Seconds): x + y = y + x := arithmetic
theorem sumMono ∀ (x y z: Seconds) (h: x < y): x + z < y + z := arithmetic
theorem scaled ∀ (x: Seconds): 2 * x = x + x := arithmetic
theorem metresComm ∀ (x y: Metres): x + y = y + x := arithmetic
theorem metresMono ∀ (x y z: Metres) (h: x < y): x + z < y + z := arithmetic
