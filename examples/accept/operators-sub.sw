-- `-` through a dictionary (docs/proposals/subtraction.md): `a - b` is
-- `Sub.sub`, from the `Sub` instance found for the operands' type. `Sub`
-- sits on top of `Add` and has one law, `(x + y) - y = x`. On `Nat` and
-- `Int` the instances are the library's, so the terms are the built-in
-- operations, as before.

import Std (Eq, Int, List, Nat)

-- A user's type with `-`: an `Add` instance, then a `Sub` one.
type Point = { x: Int, y: Int }

def Point.add (p q: Point): Point := { x = p.x + q.x, y = p.y + q.y }

def Point.minus (p q: Point): Point := { x = p.x - q.x, y = p.y - q.y }

def Point.origin: Point := { x = 0, y = 0 }

theorem Point.zeroAdd ∀ (p: Point): Point.add Point.origin p = p := match p with
  | { x, y } => rewrite Int.zeroAdd x, Int.zeroAdd y

theorem Point.assoc ∀ (p q r: Point): Point.add (Point.add p q) r = Point.add p (Point.add q r) :=
  rewrite Int.addAssoc p.x q.x r.x, Int.addAssoc p.y q.y r.y

theorem Point.comm ∀ (p q: Point): Point.add p q = Point.add q p := rewrite Int.addComm p.x q.x, Int.addComm p.y q.y

theorem Point.addSub ∀ (p q: Point): Point.minus (Point.add p q) q = p := match p with
  | { x, y } => rewrite Int.addSub x q.x, Int.addSub y q.y

instance Point.instAdd: Add Point :=
  { zero = Point.origin, add = Point.add, zeroAdd = Point.zeroAdd, assoc = Point.assoc, comm = Point.comm }

instance Point.instSub: Sub Point := { add = Point.instAdd, sub = Point.minus, addSub = Point.addSub }

def p: Point := { x = 1, y = 2 }
def q: Point := { x = 10, y = -5 }

test "points subtract" := (q - p).x == 9 ∧ (q - p).y == -7
test "mixed with +" := (p + q - p).x == 10 ∧ (p - q + q).y == 2

-- The instance's field is projected: `q - p` is `Point.minus q p`.
theorem minusIsMinus: q - p = Point.minus q p := byComputing

-- Generic code: `-` on any type with the instance, and its law.
def gap [auto sub: Sub a] (x y: a): a := x - y

theorem addThenTake ∀ [auto sub: Sub a] (x y: a): (x + y) - y = x := Sub.addSub x y

test "gap" := (gap q p).x == 9 ∧ gap 7 3 == 4 ∧ gap 3 7 == 0 ∧ gap (3: Int) 7 == -4

theorem pointsBack: (p + q) - q = p := addThenTake p q

-- On `Nat` and `Int` nothing changed: `-` stops at zero on `Nat`, and the
-- terms are `Nat.sub` and `Int.sub`, which `arithmetic` reads.
test "numbers" := 5 - 3 == 2 ∧ 3 - 5 == 0 ∧ (3: Int) - 5 == -2

theorem natSub ∀ (n m: Nat): n - m = Nat.sub n m := byComputing

theorem intSub ∀ (a b: Int): a - b = Int.sub a b := byComputing

theorem stillArithmetic ∀ (n m: Nat) (h: m ≤ n): (n - m) + m = n := arithmetic

-- The bare operator, and a `-` whose operands' type is only known later.
test "fold" := [1, 2, 3].foldLeft 10 (-) == 4
test "fold points" := ([p, p].foldLeft q (-)).x == 8 ∧ ([p, p].foldLeft q (a b => a - b)).y == -9
