-- expect-error: E-TYPE-MISMATCH
-- Every wrong arm of a `match` on a type with indices is told, as of any other,
-- with the cases that no arm matches (SW-9092).
import Std (Nat)

type Shape: Nat → Type =
  | Dot: Shape 0
  | Line (length: Nat): Shape 1
  | Box (width: Nat) (height: Nat): Shape 2

def area (n: Nat) (shape: Shape n): Nat := match shape with
  | Dot => "dot"
  | Line length => length
  | Box width height => "box"

def arms: Shape n → Nat
  | Dot => "dot"
  | Line length => nosuch
  | Box width height => "box"

def missing (n: Nat) (shape: Shape n): Nat := match shape with
  | Dot => "dot"
  | Line length => "line"
