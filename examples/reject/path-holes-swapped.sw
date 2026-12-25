-- expect-error: E-AUTO-NONE
-- Two holes of one type in another order than the function's parameters: the
-- error says which field gets which value, as it does for a table's columns.
import Std (Http, Nat, Option)
import Std.Http (Hole, Path)

type Ask = { team: Nat, limit: Option Nat, skip: Option Nat }

def list: Path Ask :=
  Path.of (team limit skip => { team, limit, skip })
    |> .hole .team (Hole.nat "id")
    |> .query .skip (Hole.nat "skip")
    |> .query .limit (Hole.nat "limit")
    |> .path
