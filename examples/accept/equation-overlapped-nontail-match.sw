-- The equation of an arm an earlier one overlaps, whose right side holds a
-- `match` that isn't its last step (SW-4299): `f.eq2` and, through it,
-- `f.induct`.
import Std (Bool, Eq, List, Nat)

def g5 (xs: List Nat): Nat := match xs with
  | [a, b, ..r] if a > b => g5 r
  | [a, ..r] =>
    1
      + (match a with
        | 0 => 0
        | Succ k => g5 r)
  | [] => 0

theorem g5Second ∀ (a: Nat) (r: List Nat)
    (h: ∀ (b: Nat) (r1: List Nat) => r = [b, ..r1] → (b < a) = False):
    g5 [a, ..r]
      = 1
        + (match a with
          | 0 => 0
          | Succ k => g5 r) :=
  g5.eq2 a r h

theorem g5Same ∀ (xs: List Nat): g5 xs = g5 xs := match induct (g5 xs) with
  | eq1 a b r h ih => byComputing
  | eq2 a r h ih => byComputing
  | eq3 => byComputing

-- A `match` inside the `match`, neither the last step.
def deep (xs: List Nat): Nat := match xs with
  | [a, b, ..r] if a > b => deep r
  | [a, ..r] =>
    1
      + (match a with
        | 0 => 0
        | Succ k =>
          2
            + (match k with
              | 0 => 5
              | Succ _ => deep r))
  | [] => 0

theorem deepSecond ∀ (a: Nat) (r: List Nat)
    (h: ∀ (b: Nat) (r1: List Nat) => r = [b, ..r1] → (b < a) = False):
    deep [a, ..r]
      = 1
        + (match a with
          | 0 => 0
          | Succ k =>
            2
              + (match k with
                | 0 => 5
                | Succ _ => deep r)) :=
  deep.eq2 a r h

-- Not recursive, with the refined variable matched itself, twice.
def flags (x y: Bool): Nat := match x, y with
  | True, True => 0
  | b, c =>
    (match b with
      | True => 1
      | False => 2)
      + (match c with
        | True => 3
        | False => 4)

theorem flagsRest ∀ (b c: Bool) (h: b = True → c = True → Void):
    flags b c
      = (match b with
        | True => 1
        | False => 2)
        + (match c with
          | True => 3
          | False => 4) :=
  flags.eq2 b c h
