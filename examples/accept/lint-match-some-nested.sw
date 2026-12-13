-- expect-warning: L-MATCH-SOME
-- Any `match … with` whose arms all give `Some e` or `None` (some of each)
-- is `x |> match some | p => e`, wherever it is written, including inside
-- another match's arm; the `None` arms may come first or in the middle, as
-- long as no value they take would, without them, reach a `Some` arm below.
-- That is another term (the `match` becomes a function applied to `x`), so
-- the fix is convertible.
import Std (Nat, Option)

type Direction = | Up | Down

type Position = { row: Nat, column: Nat }

def Position.step (position: Position) (direction: Direction): Option Position := match direction with
  | Up =>
    match position.row with
      | Zero => None
      | Succ above => Some { position | row = above }
  | Down => Some { position | row = position.row + 1 }

type Scan = | Corrupted (illegal: Nat) | Incomplete | Fine

def illegal (scan: Scan): Option Nat := match scan with
  | Incomplete => None
  | Corrupted illegal => Some illegal
  | Fine => None

-- A definition's own arms need no last `_ => None`: the `None` arm may come
-- first, and the fix (convertible) writes `:= match some`.
def Scan.corruption: (scan: Scan) → Option Nat
  | Incomplete => None
  | Corrupted illegal => Some illegal
  | _ => None
