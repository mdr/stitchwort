-- A named target is classified when its turn comes (docs/proposals/cases-closing.md
-- §4.3): `connects: Connects shape d` isn't an `∨` until `shape` is split, so
-- `cases shape, connects` splits `shape` first and `connects` in each case.
type Dir = | Up | Down | Left | Right

type Shape = | Vertical | Horizontal

def Connects (shape: Shape) (d: Dir): Prop := match shape with
  | Vertical => d = Up ∨ d = Down
  | Horizontal => d = Left ∨ d = Right

theorem noneOfThem ∀ (shape: Shape) (d: Dir)
    (connects: Connects shape d)
    (notUp: (d == Up) = False)
    (notLeft: (d == Left) = False):
    (d == Down || d == Right) = True :=
  cases shape, connects
