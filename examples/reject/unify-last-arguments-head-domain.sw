-- expect-error: E-TYPE-MISMATCH
-- `?p [b]` against `t ?g`, with `b` a local `Bool` and `t` a local `List
-- Char → Type`: neither `[b]` (whose head is a variable) nor `t` has a
-- type known here, but `?p: List Bool → Type` says its argument is a `List
-- Bool`, so `[b]` isn't paired with `?g: List Char` and the comparison
-- fails as a mismatch (SW-5485: it solved `?g` with `[b]`, and the message
-- showed `b.code = b.code`).
def app [p: List Bool → Type] (b: Bool) (x: p [b]): p [b] := x

def firstCode (chars: List Char): Nat := match chars with
  | [] => 0
  | [c, .._] => c.code

def probe (b: Bool) (t: List Char → Type) (mk: (g: List Char) → t g)
    (use: ∀ (g: List Char) => t g → firstCode g = firstCode g):
    Nat :=
  let e := use _ (app b (mk _))
  let f: 1 = 1 := e
  0
