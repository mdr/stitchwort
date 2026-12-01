-- A comment on a shorthand record update's base moves after the bar, as
-- one in a full update does, and the comment check keeps it on the base
-- (SW-5369).
import Std (Nat)

type Pos = { row: Nat, column: Nat }
def f (p: Pos) (column: Nat): Pos :=
  { p -- c
    | column }
