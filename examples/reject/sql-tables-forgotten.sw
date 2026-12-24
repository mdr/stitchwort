-- expect-error: E-TYPE-MISMATCH
--| A service that doesn't give `Sql.overPostgres` its tables: nothing
--| would compare them with the schema, so a renamed column would be
--| found by a request. The call needs `(tables := [Jobs.table.described])`.
namespace SqlTablesForgotten

import Std (Clock, Entropy, Fail, List, Nat, Net, Postgres, Sql)

@[sql]
type Job = { id: Nat }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def count (settings: Postgres.Settings) (schema: Sql.Schema): {Net, Clock, Entropy, Fail} Nat :=
  Sql.overPostgres settings schema (() => Jobs.table.all.fetch.length)
