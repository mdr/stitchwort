-- expect-error: E-TYPE-MISMATCH
-- One of the two columns may be null: the library's note names `.orZero`.

import Std (Int, Nat, Option, Sql)
import Std.Sql (Expr)

type Invoice = { total: Nat, discount: Option Nat }

def left: Expr Invoice Int := (Sql.the .total).minus (Sql.the .discount)
