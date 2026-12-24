-- expect-error: E-MARK-FIELD
-- A field of a record marked `@[sql]` is a column, and a list is none.
import Std (List, Nat, Sql)

@[sql]
type Runner = { id: Nat, times: List Nat }
