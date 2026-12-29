-- expect-warning: W-ARRAY-COPY
-- Where a `match` after the change still uses the array, the warning points
-- at the use in the arm that keeps it: not at the `let` the change is in, nor
-- at an arm that reads only another field (docs/codes/W-ARRAY-COPY.md).
import Std (Array, List, Nat, Option)

type Duo = { left: Array Nat, right: Array Nat }

def growLeft (duo: Duo) (k: Nat): Nat :=
  let grown := duo.left.push 1
  match k with
    | Zero => duo.right.size + grown.size
    | Succ _ => duo.right.size + duo.left.size + grown.size

def growLater (cells: Array Nat) (k: Nat): Nat :=
  let grown := cells.push 1
  match k with
    | Zero => grown.size
    | Succ m => grown.size + m + cells.size

type Game = { cells: Array Nat, turn: Nat }

def put (game: Game) (i: Nat): Game := match game with | { cells, turn } => { cells = cells.set i 1, turn }

-- The second `match` is the use.
def putAndOld (game: Game) (i: Nat): Nat := match put game i with
  | { cells, .. } =>
    match game with
      | { cells = old, .. } => cells.getOr 0 0 + old.getOr 0 0

def pushPop (pushed: Array Nat) (n: Nat): (Array Nat, Nat) := (List.range 0 n).foldLeft (pushed, 0) (state i =>
  match state.fst.pop with
    | Some (rest, x) => (rest, state.snd + x)
    | None => state)
