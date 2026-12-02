-- expect-error: E-TYPE-MISMATCH
-- `?p [True]` against `t ?g`, with `t` a local `List Char → Type`, isn't a
-- pattern, and matching the last arguments would solve `?g: List Char`
-- with `[True]`. `t` has no known type here, but `?p`'s says its argument
-- is a `List Bool`, and so does `[True]`'s head, so the two aren't paired
-- and the comparison fails as a mismatch (SW-5485: it solved `?g` with
-- `[True]`, and the message showed `True.code = True.code`).
def app [p: List Bool → Type] (x: p [True]): p [True] := x

def firstCode (chars: List Char): Nat := match chars with
  | [] => 0
  | [c, .._] => c.code

def probe (t: List Char → Type) (mk: (g: List Char) → t g)
    (use: ∀ (g: List Char) => t g → firstCode g = firstCode g):
    Nat :=
  let e := use _ (app (mk _))
  let f: 1 = 1 := e
  0
