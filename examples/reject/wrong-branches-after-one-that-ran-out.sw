-- expect-error: E-TYPE-MISMATCH
-- As wrong-branch-after-one-that-ran-out.sw, where several branches after it are
-- wrong: an `if` chain and guards tell them all (SW-9092).
import Std (Bool, Eq, Nat)

def flip: Bool → Bool
  | True => False
  | False => True

def isEven: Nat → Bool
  | Zero => True
  | Succ n => flip (isEven n)

def chain (n: Nat): Nat :=
  if n < 3 then
    let big: isEven 3000000 = True := byComputing
    1
  else if n < 4 then "four"
  else if n < 5 then 5
  else if n < 6 then "six"
  else "rest"

def guarded (n: Nat): Nat := match n with
  | m if m < 3 =>
    let big: isEven 3000000 = True := byComputing
    1
  | m if m < 5 => "guard"
  | m if m < 7 => 2
  | _ => "last"
