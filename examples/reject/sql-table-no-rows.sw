-- expect-error: E-TYPE-MISMATCH
--| A table whose field of the model holds one number, not a list of rows.
namespace SqlTableNoRows

import Std (List, Nat, Sql)

@[sql]
type Runner = { id: Nat }

type Race = { runners: List Runner, laps: Nat }

def Runners.table: Sql.Table Race Runner := Sql.table .laps (key := .id)
