namespace Nested

import Std (Sql, List, Nat, Text)

type Weight = { grams: Nat }
type Parcel = { id: Nat, weight: Weight }
type Depot = { parcels: List Parcel }

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id grams: Nat) => { id, weight = { grams } }) |> .with (.id) |> .with (.weight.grams),
  whole = parcel => byComputing,
  key = Sql.unique (.id),
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def heavy: Sql.Query Depot Parcel := Parcels.table.all |> .where (.weight.grams) (Sql.atLeast 5)

test "a field of a field is a column named by both" :=
  heavy.statement.text == "select \"id\", \"weight.grams\" from \"parcels\" where \"weight.grams\" >= $1"
    ∧ (heavy.run { parcels = [{ id = 1, weight = { grams = 9 } }, { id = 2, weight = { grams = 1 } }] }).map .id == [1]
