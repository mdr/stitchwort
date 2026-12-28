-- expect-error: E-TYPE-MISMATCH
-- `few` is about `ys` and the goal about `xs`. The implicit `c` can't be read off
-- `few` alone, and the goal says it: the error shows the two lists, written with a
-- dot as by name, not `_c`, which nothing is wrong with.
import Std (Bool, List, Nat)

type Condition = { truth: Nat → Bool, name: Nat }

def Condition.holds (c: Condition) (n: Nat): Bool := c.truth n

def is (n: Nat): Condition := { truth = x => x == n, name = 2 }

def Few (xs: List Nat): Prop := xs.length ≤ 3

theorem Few.kept ∀ [c: Condition] [xs: List Nat]
    (few: Few (xs.filter (x => c.holds x))) (limit: Nat):
    Few (xs.filter (x => c.holds x)) :=
  few

theorem dotted ∀ (n: Nat) (xs ys: List Nat)
    (few: Few (ys.filter (x => (is n).holds x))):
    Few (xs.filter (x => (is n).holds x)) :=
  few.kept 3

theorem named ∀ (n: Nat) (xs ys: List Nat)
    (few: Few (ys.filter (x => (is n).holds x))):
    Few (xs.filter (x => (is n).holds x)) :=
  Few.kept few 3

theorem right ∀ (n: Nat) (xs: List Nat)
    (few: Few (xs.filter (x => (is n).holds x))):
    Few (xs.filter (x => (is n).holds x)) :=
  few.kept 3
