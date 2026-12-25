-- expect-error: E-NONEXHAUSTIVE
-- An arm belongs to the nearest `match` before it, so those of the outer
-- `match` after an inner one on one line are the inner one's. The error for
-- the outer one's missing cases points at the first of them, where its
-- pattern can only be the outer one's, or where the inner one has that case
-- already (SW-8026).
import Std (Nat, Option)

type Colour = | Red | Green | Blue

def otherType (colour: Colour) (found: Option Nat): Nat := match colour with
  | Red => match found with | None => 0 | Some n => n
  | Green => 1
  | Blue => 2

def sameType (first second: Option Nat): Nat := match first with
  | None => match second with | None => 0 | Some n => n
  | Some n => n

def anyValue (first second: Option Nat): Nat := match first with
  | None => match second with | None => 0 | Some n => n
  | other => 1

-- Either could have the arm, but it is lined up with the outer one's.
def linedUp (first second: Option Nat): Nat := match first with
  | None => match second with | None => 0
  | Some n => n

-- No label: nothing says that the arm was meant for the outer one.
def needed (first second: Option Nat): Nat := match first with
  | None => match second with | None => 0 | Some n => n
