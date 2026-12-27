-- expect-error: E-TYPE-MISMATCH

-- `few` fits `Few.kept`, as `right` shows, and what is wrong is the argument
-- `wrong`. The error is there. A call that fails is tried again in another way,
-- which can't always read the implicit `c` off `few`, and stops at `few`.

import Std (List, Nat)

type Condition = { truth: Nat → Bool, name: Nat }

def Condition.holds (c: Condition) (n: Nat): Bool := c.truth n

def is (n: Nat): Condition := { truth = x => x == n, name = 2 }

def Few (xs: List Nat): Prop := xs.length ≤ 3

theorem Few.kept ∀ [c: Condition] [xs: List Nat]
    (few: Few (xs.filter (x => c.holds x))) (limit: Nat)
    (small: limit ≤ 3):
    Few (xs.filter (x => c.holds x)) :=
  few

theorem Few.done ∀ [c: Condition] [xs: List Nat]
    (few: Few (xs.filter (x => c.holds x))) (limit: Nat)
    (small: Nat → limit ≤ 3):
    Few (xs.filter (x => c.holds x)) :=
  few

theorem right ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (small: limit ≤ 3):
    Few (xs.filter (x => (is n).holds x)) :=
  few.kept limit small

theorem byDot ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  few.kept limit wrong

theorem byName ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  Few.kept few limit wrong

theorem namedArguments ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  few.kept (small := wrong) (limit := limit)

theorem aHole ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  few.kept _ wrong

theorem inALambda ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  few.done limit (_ => wrong)

theorem inATuple ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) ∧ 0 = 0 :=
  (few.kept limit wrong, byComputing)

theorem inAnArm ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  match limit with
    | 0 => few.kept 0 byComputing
    | Succ _ => few.kept limit wrong

theorem inAChain ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (small: limit ≤ 3)
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  (few.kept limit small).kept limit wrong

theorem inAnArgument ∀ (n limit: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (small: limit ≤ 3)
    (wrong: limit ≤ 4):
    Few (xs.filter (x => (is n).holds x)) :=
  Few.kept (few.kept limit wrong) limit small

-- Here it is the receiver that doesn't fit, and the error is there.
theorem theReceiver ∀ (n limit: Nat) (xs ys: List Nat)
    (few: Few (xs.filter (x => (is n).holds x)))
    (wrong: limit ≤ 4):
    Few (ys.filter (x => (is n).holds x)) :=
  few.kept limit wrong
