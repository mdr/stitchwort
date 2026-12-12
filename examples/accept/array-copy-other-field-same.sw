-- expect-warning: W-ARRAY-COPY
-- The array's own field read again after the change still holds it, so the
-- change copies; only other fields are free (`array-copy-other-field.sw`,
-- docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Game = { cells: Array Nat, turn: Nat }

def Game.markSize (game: Game) (i: Nat): Nat :=
  ({ game | cells = game.cells.set i game.turn }: Game).cells.size + game.cells.size

def main(): {IO} () :=
  IO.print (if ({ cells = Array.replicate 4 0, turn = 3 }: Game).markSize 1 = 8 then "ok" else "wrong")
