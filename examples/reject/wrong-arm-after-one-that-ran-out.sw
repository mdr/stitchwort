-- expect-error: E-TYPE-MISMATCH
-- Arms after one that runs out of what a check may take. Each is looked at with
-- a few steps of its own, so its mistake is told too (SW-8901), as that of an arm
-- before is (wrong-arm-beside-one-that-ran-out.sw).
import Std (Eq, Nat, List)

def flip: Bool → Bool
  | True => False
  | False => True

def isEven: Nat → Bool
  | Zero => True
  | Succ n => flip (isEven n)

-- By numbers.
def size (n: Nat): Nat :=
  match n with
    | 0 =>
      let big: isEven 3000000 = True := byComputing
      1
    | 1 => "one"
    | _ => "many"

-- By constructors.
def first (xs: List Nat): Nat :=
  match xs with
    | [] =>
      let big: isEven 3000000 = True := byComputing
      1
    | [x, ..rest] => "some"

-- One inside another: the arms after of both.
def both (xs: List Nat) (b: Bool): Nat :=
  match b with
    | True =>
      match xs with
        | [] =>
          let big: isEven 3000000 = True := byComputing
          1
        | [x, ..rest] => "inner"
    | False => "outer"

-- The others are right: only that it ran out.
def right (n: Nat): Nat :=
  match n with
    | 0 =>
      let big: isEven 3000000 = True := byComputing
      1
    | _ => n
