-- `x ∉ xs` and `x ∈ xs` as a `Bool` (an operand of `&&`, a `match`
-- scrutinee) are the list's decision's test, `(List.decMem x xs).holds`,
-- under `.not` for `∉`. A fact about one reads in layers: `not` first
-- (`… = False`), then `x ∉ xs` through the decision, so `.read.read` takes
-- it to the proposition; a fact built from the proposition needs no
-- conversion.
import Std (Bool, List, Nat)

theorem memberOf ∀ (a: Bool) (x: Nat) (xs: List Nat) (h: (a && x ∈ xs) = True): x ∈ xs := h.right.read

theorem notMemberOf ∀ (a: Bool) (x: Nat) (xs: List Nat) (h: (a && x ∉ xs) = True): x ∉ xs := h.right.read.read

theorem notMemberByPattern ∀ (a: Bool) (x: Nat) (xs: List Nat) (h: (a && x ∉ xs) = True): x ∉ xs := match h with
  | Both _ free => free.read.read

theorem notMemberBuilt ∀ (a: Bool) (x: Nat) (xs: List Nat) (ha: a = True) (absent: x ∉ xs): (a && x ∉ xs) = True :=
  Both ha absent

-- `auto` reads it too, in both layers.
def absent (x: Nat) (xs: List Nat) [auto ok: x ∉ xs]: Nat := x

def absentFromGuarded (a: Bool) (x: Nat) (xs: List Nat) (h: (a && x ∉ xs) = True): Nat := absent x xs
