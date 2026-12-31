-- A `match` with the same arms as the helper that `cases` makes to refute
-- `Red = Green` still has its equations, in the declaration of the `cases`
-- and in one that mentions it (SW-5250).
type Colour = | Red | Green | Blue

def next (first: Colour): Colour := match first with
  | Red => Green
  | Green => Blue
  | Blue => Red

def early: Nat :=
  let different: Red ≠ Green := wrong => cases
  3

def same (first: Colour): Prop :=
  let different: Red ≠ Green := wrong => cases
  match next first with
    | Red => Unit
    | Green => Void
    | Blue => Void

def later (first: Colour) (known: early = early): Prop := match next first with
  | Red => Unit
  | Green => Void
  | Blue => Void

theorem sameAtBlue: same Blue = Unit := same.eq.red Blue byComputing

theorem laterAtBlue ∀ (known: early = early): later Blue known = Unit := later.eq.red Blue known byComputing
