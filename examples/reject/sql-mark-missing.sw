-- expect-error: E-INSTANCE-NONE
-- The record has no mark, and the message says which to write.
import Std (List, Nat, Sql)

type Runner = { id: Nat }
type Race = { runners: List Runner }

def Runners.table: Sql.Table Race Runner := Sql.tableOf "runners" (.runners) (key := (.id))
