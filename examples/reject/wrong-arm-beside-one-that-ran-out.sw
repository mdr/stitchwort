-- expect-error: E-TYPE-MISMATCH
-- One arm is wrong and the next runs out of what a check may take. The wrong
-- arm is what can be mended, so it is the error, with a note that another
-- stopped the check: not only that it stopped (SW-8819).
import Std (Eq, Nat)

def flip: Bool → Bool
  | True => False
  | False => True

def isEven: Nat → Bool
  | Zero => True
  | Succ n => flip (isEven n)

def size (n: Nat): Nat :=
  match n with
    | 0 => "none"
    | _ =>
      let big: isEven 3000000 = True := byComputing
      1

-- In a local function.
def outer (n: Nat): Nat :=
  def inner (m: Nat): Nat := match m with
    | 0 => "none"
    | _ =>
      let big: isEven 3000000 = True := byComputing
      1
  inner n

-- In a body with a syntax error, whose other lines are checked all the same.
def broken (n: Nat): Nat :=
  let size: Nat := match n with
    | 0 => "none"
    | _ =>
      let big: isEven 3000000 = True := byComputing
      1
  let bad := (1 +
  size
