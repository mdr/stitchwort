-- expect-error: E-DUPLICATE
-- The function that `Fail.recover` is given for a failure can't fail itself. The
-- error is at that one, not at the computation that may, and says how to fail
-- again with another message.
import Std (Fail, Text)

def risky (): {Fail} Text := Fail.fail "low"

def again (): {Fail} Text := Fail.recover (why => Fail.fail "outer: ${why}") (() => risky ())

def asAValue (): {Fail} Text := match Fail.toResult (() => risky ()) with
  | Ok text => text
  | Err why => Fail.fail "outer: ${why}"
