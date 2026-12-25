-- expect-error: E-TYPE-MISMATCH
-- A path of a record without the hole of one field: the error names that
-- field, not the function's last parameter, which the type shows as missing.
import Std (Http, Nat, Option, Text)
import Std.Http (Hole, Path)

type Ask = { team: Nat, part: Option Text, limit: Option Nat, skip: Option Nat }

def list: Path Ask :=
  Path.of (team part limit skip => { team, part, limit, skip })
    |> .at "teams"
    |> .hole .team (Hole.nat "id")
    |> .query .limit (Hole.nat "limit")
    |> .query .skip (Hole.nat "skip")
    |> .path

-- The last one: the type names it already.
def noSkip: Path Ask :=
  Path.of (team part limit skip => { team, part, limit, skip })
    |> .hole .team (Hole.nat "id")
    |> .query .part (Hole.text "q")
    |> .query .limit (Hole.nat "limit")
    |> .path

-- Two of them.
def two: Path Ask :=
  Path.of (team part limit skip => { team, part, limit, skip })
    |> .query .part (Hole.text "q")
    |> .query .skip (Hole.nat "skip")
    |> .path
