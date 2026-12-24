-- expect-error: E-ATTRIBUTE
-- One error, not another for the columns the type then lacks.
import Std (Nat, Sql)

@[sql, sql]
type Runner = { id: Nat }
