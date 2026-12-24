-- expect-error: E-INSTANCE-NONE
-- A field of a record marked `@[sql]` is a column, and a list is none.
import Std (List, Nat, Sql)

@[sql]
type Runner = { id: Nat, times: List Nat }
