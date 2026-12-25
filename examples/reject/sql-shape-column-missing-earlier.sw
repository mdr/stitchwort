-- expect-error: E-NOT-A-FIELD
--| A table's shape that leaves out a column that isn't the last: the error
--| names that column, not the function's last parameter.
namespace SqlShapeColumnMissingEarlier

import Std (List, Nat, Sql, Text)

type Job = { id: Nat, bike: Text, owner: Text }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of (id bike owner => { id, bike, owner }) |> .with .id |> .with .owner |> .columns]
