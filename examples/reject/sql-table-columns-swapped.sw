-- expect-error: E-AUTO-NONE
--| Two columns of one type in the wrong order: the error names both.
namespace SqlTableColumnsSwapped

import Std (Bool, List, Nat, Sql, Text)

type Job = { id: Nat, bike: Text, owner: Text, done: Bool }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs
    (key := .id)
    [columns := Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.owner)
      |> .with (.bike)
      |> .with (.done)
      |> .columns]
