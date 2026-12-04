-- Prefix `-` on a call whose arguments are number literals (SW-5844): the
-- call's result type decides the `-`, as it decides a `+`. `-(at 1 2)` is
-- `Neg.neg` on a `Step`; the literals inside the call are its own
-- arguments, not the group's, and don't make the group a number. A `-`
-- with nothing else to say its type still makes an `Int`.

import Std (Float, Int, id)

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

def at (x y: Int): Step := { dx = x, dy = y }

test "a negated call" := -(at 1 2) == at (-1) (-2) ∧ (-(at 1 2)) == at (-1) (-2)

-- Beside literals elsewhere in the expression, and with `+` and binary `-`.
test "mixed" := -(at 1 2) + at 3 4 == at 2 2 ∧ at 5 5 - -(at 1 2) == at 6 7 ∧ -(at 1 2) - at 1 1 == at (-2) (-3)

-- Binary `-` on calls alone already took its type from them.
test "binary" := at 5 5 - at 1 2 == at 4 3

-- On numbers the order is as before (D732): a call with a literal inside
-- doesn't decide before the `-` makes the group an `Int`, so `-(id 4)` is
-- an `Int`, not a negative `Nat`.
test "numbers" := -(Int.abs (-3)) == -3 ∧ -(id 4) == -4

-- A call that returns a `Float` decides it (D3943): `-(Float.ofInt 5)` is
-- a negative `Float`, with or without a typed operand beside it.
def minusFive (x: Float): Bool := -(Float.ofInt 5) == x

def minusFives: Bool := -(Float.ofInt 5) == -(Float.ofInt 5)

theorem negatedCall: -(at 1 2) = Step.negate (at 1 2) := byComputing
