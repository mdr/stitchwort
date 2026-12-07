-- Prefix `-` through a dictionary (docs/proposals/subtraction.md §3.2):
-- `-x` is `Neg.neg`, from the `Neg` instance found for the operand's type.
-- `Neg` sits on top of `Sub` and has one law, `x + (-x) = 0`. On `Int` the
-- instance is the library's, so the term is `Int.neg`, as before; `Nat`
-- has no `Neg`.

import Std (Eq, Float, Int, List, Nat)

-- A user's type with prefix `-`: `Add`, then `Sub`, then `Neg`.
type Step = { dx: Int, dy: Int }

def Step.add (s t: Step): Step := { dx = s.dx + t.dx, dy = s.dy + t.dy }

def Step.minus (s t: Step): Step := { dx = s.dx - t.dx, dy = s.dy - t.dy }

def Step.negate (s: Step): Step := { dx = -s.dx, dy = -s.dy }

def Step.none: Step := { dx = 0, dy = 0 }

theorem Step.zeroAdd ∀ (s: Step): Step.add Step.none s = s := match s with
  | { dx, dy } => rewrite Int.zeroAdd dx, Int.zeroAdd dy

theorem Step.assoc ∀ (s t u: Step): Step.add (Step.add s t) u = Step.add s (Step.add t u) :=
  rewrite Int.addAssoc s.dx t.dx u.dx, Int.addAssoc s.dy t.dy u.dy

theorem Step.comm ∀ (s t: Step): Step.add s t = Step.add t s := rewrite Int.addComm s.dx t.dx, Int.addComm s.dy t.dy

theorem Step.addSub ∀ (s t: Step): Step.minus (Step.add s t) t = s := match s with
  | { dx, dy } => rewrite Int.addSub dx t.dx, Int.addSub dy t.dy

theorem Step.addNeg ∀ (s: Step): Step.add s (Step.negate s) = Step.none := rewrite Int.addNeg s.dx, Int.addNeg s.dy

instance Step.instAdd: Add Step :=
  { zero = Step.none, add = Step.add, zeroAdd = Step.zeroAdd, assoc = Step.assoc, comm = Step.comm }

instance Step.instSub: Sub Step := { add = Step.instAdd, sub = Step.minus, addSub = Step.addSub }

instance Step.instNeg: Neg Step := { sub = Step.instSub, neg = Step.negate, addNeg = Step.addNeg }

def here: Step := { dx = 4, dy = 1 }
def step: Step := { dx = 1, dy = -2 }

test "a step back" := (-step).dx == -1 ∧ (-step).dy == 2
test "mixed with + and -" := (here + -step).dx == 3 ∧ (here - -step).dy == -1 ∧ (-step + here).dy == 3
test "twice" := (-(-step)).dx == 1

def back (s: Step): Step := -s

-- The instance's field is projected: `-step` is `Step.negate step`.
theorem negIsNegate: -step = Step.negate step := byComputing

-- Generic code: prefix `-` on any type with the instance, and its law. The
-- `+` and binary `-` beside it come from the same dictionary's parents.
def opposite [auto neg: Neg a] (x: a): a := -x

def away [auto neg: Neg a] (x y: a): a := x - y + -y

theorem cancels ∀ [auto neg: Neg a] (x: a): x + -x = Add.zero := Neg.addNeg x

test "opposite" := (opposite step).dy == 2 ∧ opposite (3: Int) == -3 ∧ (away here step).dx == 2

theorem stepsCancel: step + -step = Step.none := cancels step

-- On `Int` nothing changed: the term is `Int.neg`, which `arithmetic`
-- reads, and a `-` with nothing else to say its type makes an `Int`.
theorem intNeg ∀ (a: Int): -a = Int.neg a := byComputing

theorem stillArithmetic ∀ (a b: Int): a - b = a + -b := arithmetic

test "numbers" := -(2: Int) + 2 == 0 ∧ (-1.5: Float) + 1.5 == 0.0 ∧ [3, 4].map (n => -n) == [-3, -4]

-- A `-` whose operand's type is only known from what is expected.
test "map" := ([step, here].map (s => -s)).map (.dx) == [-1, -4]
