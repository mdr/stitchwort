-- `stitchwort eval eval-a-map.sw 'doubled 9 start'`
import Std (Map, Nat, Text)

type State = { vars: Map Text Nat, printed: List Nat }

def start: State := { vars = Map.empty.insert "x" 1, printed = [] }

def doubled (turns: Nat) (state: State): State := match turns with
  | Zero => state
  | Succ fewer =>
    doubled fewer { state | vars = state.vars.insert "x" (state.vars.get "x" |> .getOrElse 0 |> (n => n * 2)) }
