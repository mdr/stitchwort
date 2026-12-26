-- expect-error: E-ABILITY
-- `named-function-before-wider.sw` with an ability that the function's own type
-- lacks: the advice is to add it, and is right.
import Std (Emit, Fail, IO, Nat, Text)

def work (): {Emit Text, Fail} Nat :=
  Emit.emit "started"
  Fail.fail "no more"

def named (): {IO} Nat := Emit.forEach IO.printError (() => work ())
