-- expect-error: E-TYPE-MISMATCH
-- As wrong-arm-after-one-that-ran-out.sw, for the other ways of having branches:
-- a type with indices, an `if`'s `else` and what comes after a guard (SW-8944).
import Std (Bool, Eq, Nat)

def flip: Bool → Bool
  | True => False
  | False => True

def isEven: Nat → Bool
  | Zero => True
  | Succ n => flip (isEven n)

type Shape: Nat → Type =
  | Dot: Shape 0
  | Line (length: Nat): Shape 1
  | Box (width: Nat) (height: Nat): Shape 2

-- By the constructors of a type with indices.
def area (n: Nat) (shape: Shape n): Nat := match shape with
  | Dot =>
    let big: isEven 3000000 = True := byComputing
    0
  | Line length => "line"
  | Box width height => "box"

-- An `if`.
def branch (b: Bool): Nat :=
  if b then
    let big: isEven 3000000 = True := byComputing
    1
  else "other"

-- One inside another: the `else` of both.
def nested (a b: Bool): Nat :=
  if a then
    if b then
      let big: isEven 3000000 = True := byComputing
      1
    else "inner"
  else "outer"

-- After a guard.
def guarded (n: Nat): Nat := match n with
  | m if m < 3 =>
    let big: isEven 3000000 = True := byComputing
    1
  | m if m < 5 => "guard"
  | _ => 0

-- After one in a proof.
theorem proved ∀ (n: Nat): n = n := match n with
  | m if m < 3 =>
    let big: isEven 3000000 = True := byComputing
    byComputing
  | _ => "rest"

-- The others are right: only that it ran out.
def right (b: Bool): Nat :=
  if b then
    let big: isEven 3000000 = True := byComputing
    1
  else 0
