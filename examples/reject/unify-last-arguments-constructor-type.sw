-- expect-error: E-TYPE-MISMATCH
-- `?p ?g` against `t [True]`, with `t` a local `List Bool → Type`, isn't a
-- pattern (`?g` is an unknown, not a variable), and matching the last
-- arguments would solve `?g: List Char` with `[True]`. `t`'s type isn't
-- known here, but `[True]`'s is in full, `List Bool`, from its head, so the
-- two aren't paired and the comparison fails as a mismatch (SW-5485: a
-- constructor's type was known only as "a `List`", so it solved `?g` with
-- `[True]`, and the message showed `True.code = True.code`).
def firstCode (chars: List Char): Nat := match chars with
  | [] => 0
  | [c, .._] => c.code

def use [p: List Char → Type] [g: List Char] (x: p g): firstCode g = firstCode g := byComputing

def probe (t: List Bool → Type) (v: t [True]): Nat :=
  let e := use v
  let f: 1 = 1 := e
  0
