-- `flag ?p ?d.holds` against `flag (Succ x = y) (near x y)` is met twice: in the
-- arguments of the calls around it, where the two fields aren't compared by
-- their records and it fails, and in those calls unfolded, where it is equal.
-- What was found in the first place mustn't answer in the second: it did, and
-- both uses were refused (E-TYPE-MISMATCH). (SW-8584)
import Std (Nat, DecEq, Decidable)

def two (n: Nat): Nat := 2

def choose (b: Bool) (n: Nat): Nat := match b with
  | True => n
  | False => n

def pick (b: Bool) (n: Nat): Nat := choose b n

def near (a b: Nat): Bool := Succ a == b

def gate (b: Bool): Bool := match b with
  | True => True
  | False => False

def flag (p: Prop) (b: Bool): Bool := gate b

def outer (b: Bool): Bool := gate b

theorem inside ∀ (p: Prop) (d: Decidable p) (b: Bool):
    (pick b (two 3), outer (flag p d.holds)) = (2, outer (flag p d.holds)) :=
  match b with
    | True => byComputing
    | False => byComputing

theorem useInside ∀ (x y: Nat):
    (pick True (two 4), outer (flag (Succ x = y) (near x y))) = (2, outer (flag (Succ x = y) (near x y))) :=
  inside _ _ _

theorem beside ∀ (p: Prop) (d: Decidable p) (b: Bool):
    (gate (flag p d.holds), pick b (two 3)) = (gate (flag p d.holds), 2) :=
  match b with
    | True => byComputing
    | False => byComputing

theorem useBeside ∀ (x y: Nat):
    (gate (flag (Succ x = y) (near x y)), pick True (two 4)) = (gate (flag (Succ x = y) (near x y)), 2) :=
  beside _ _ _
