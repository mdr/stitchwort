-- expect-error: E-AUTO-NONE
--| A shape that changes a column's value on the way in: a row read back
--| wouldn't be the row that was written.
namespace SqlTableColumnChanged

import Std (List, Nat, Sql, Text)

type Job = { id: Nat, owner: Text }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of ((id: Nat) (owner: Text) => { id, owner = owner.trim })
      |> .with (.id)
      |> .with (.owner)
      |> .columns]
