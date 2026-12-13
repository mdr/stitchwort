-- A `cases` that fails after a split found its scrutinee in a partly
-- unfolded hypothesis is made again without the partial unfold, as `match`
-- and `rewrite` are (SW-6777). In `atCorner`'s second `cases`, the split
-- found on the partial reading of `two` leaves cases where `arithmetic`
-- can't close `spot.column + 1 = side`; on the computed reading it can.
type Spot = { row: Nat, column: Nat }

type Way = | North | East | South | West

def Spot.step (spot: Spot): Way → Option Spot
  | North =>
    match spot.row with
      | Zero => None
      | Succ above => Some { spot | row = above }
  | East => Some { spot | column = spot.column + 1 }
  | South => Some { spot | row = spot.row + 1 }
  | West =>
    match spot.column with
      | Zero => None
      | Succ before => Some { spot | column = before }

def Spot.within (spot: Spot) (side: Nat): Bool := spot.row < side && spot.column < side

def around (side: Nat) (spot: Spot): List Spot :=
  [North, East, South, West].filterMap spot.step |> .filter (.within side)

theorem aroundLength ∀ (side: Nat) (spot: Spot)
    (inside: spot.row < side ∧ spot.column < side):
    (around side spot).length
      = (if 0 < spot.row then 1 else 0)
        + (if spot.row + 1 < side then 1 else 0)
        + (if 0 < spot.column then 1 else 0)
        + (if spot.column + 1 < side then 1 else 0) :=
  let (rowIn, columnIn) := inside
  match spot with
    | { row = Zero, column = Zero } => cases
    | { row = Zero, column = Succ column } => cases
    | { row = Succ row, column = Zero } => cases
    | { row = Succ row, column = Succ column } => cases

theorem atCorner ∀ (side: Nat) (spot: Spot)
    (inside: spot.row < side ∧ spot.column < side)
    (wide: 3 ≤ side)
    (two: (around side spot).length = 2):
    (spot.row = 0 ∨ spot.row + 1 = side) ∧ (spot.column = 0 ∨ spot.column + 1 = side) :=
  let (rowIn, columnIn) := inside
  let counted := rewrite aroundLength side spot inside at two then two
  Both
    (if top: spot.row = 0 then Inl top else Inr (cases then arithmetic))
    (if left: spot.column = 0 then Inl left else Inr (cases then arithmetic))
