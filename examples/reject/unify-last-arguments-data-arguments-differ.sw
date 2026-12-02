-- expect-error: E-TYPE-MISMATCH
-- `?p [True]` against `Box ?g` isn't a pattern, and matching the last
-- arguments would solve `?g: List Char` with `[True]`, a list of `Bool`s.
-- The heads' types, `List Bool → Type` and `List Char → Type`, differ only
-- in an element type, which the unifier compares too, so it doesn't pair
-- them, and the comparison fails as a mismatch (SW-5473: it solved `?g`
-- with `[True]`, and the message showed `True.code = True.code`; in a
-- search, the same pairing made core crash taking a constructor's field).
def app [p: List Bool → Type] (x: p [True]): p [True] := x

def Box (chars: List Char): Type := match chars with
  | [] => Nat
  | [_, .._] => Nat

def firstCode (chars: List Char): Nat := match chars with
  | [] => 0
  | [c, .._] => c.code

def probe (mk: (g: List Char) → Box g) (use: ∀ (g: List Char) => Box g → firstCode g = firstCode g): Nat :=
  let e := use _ (app (mk _))
  let f: 1 = 1 := e
  0
