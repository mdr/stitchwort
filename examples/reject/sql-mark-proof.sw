-- expect-error: E-MARK-FIELD
-- A row is made from whatever its columns hold, so nothing proves a fact
-- about them.
import Std (Nat, Sql)

@[sql]
type Loan = { id: Nat, lent: Nat, due: Nat, inOrder: lent ≤ due }
