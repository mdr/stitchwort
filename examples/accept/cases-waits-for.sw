-- `cases` splits what a fact waits for (SW-6708; docs/proposals/cases-closing.md
-- §4.1, step 2.3): a hypothesis whose own type is stuck (`Connects shape d`,
-- a `match` on `shape`) aims a split at `shape`, and an equation stuck on both
-- sides (`d.opposite = d`) aims one at `d`. The shapes are 2026 day 9's
-- `otherEndOfConnects`, `twoEnds` and `oppositeDiffers`, which needed `cases
-- shape then …` or `cases d` before.
import Std (Option)

type Dir = | Up | Right | Down | Left

def Dir.opposite (d: Dir): Dir := d.after 2

type Shape = | Vertical | Horizontal | DownRight | DownLeft | UpRight | UpLeft

type Ends = { one: Dir, other: Dir }

def Shape.ends (shape: Shape): Ends := match shape with
  | Vertical => { one = Up, other = Down }
  | Horizontal => { one = Left, other = Right }
  | DownRight => { one = Down, other = Right }
  | DownLeft => { one = Down, other = Left }
  | UpRight => { one = Up, other = Right }
  | UpLeft => { one = Up, other = Left }

def Shape.otherEnd (shape: Shape) (arrivedFrom: Dir): Option Dir :=
  let ends := shape.ends
  if arrivedFrom == ends.one then Some ends.other
  else if arrivedFrom == ends.other then Some ends.one
  else None

def Connects (shape: Shape) (d: Dir): Prop := match shape with
  | Vertical => d = Up ∨ d = Down
  | Horizontal => d = Left ∨ d = Right
  | DownRight => d = Down ∨ d = Right
  | DownLeft => d = Down ∨ d = Left
  | UpRight => d = Up ∨ d = Right
  | UpLeft => d = Up ∨ d = Left

theorem oppositeDiffers ∀ (d: Dir): d.opposite ≠ d := cases

theorem otherEndOfConnects ∀ (shape: Shape) (arrivedFrom: Dir)
    (connects: Connects shape arrivedFrom)
    (none: shape.otherEnd arrivedFrom = None):
    Void :=
  cases

theorem twoEnds ∀ (shape: Shape) (one other d: Dir)
    (connectsOne: Connects shape one)
    (connectsOther: Connects shape other)
    (different: one ≠ other)
    (connects: Connects shape d):
    d = one ∨ d = other :=
  cases
