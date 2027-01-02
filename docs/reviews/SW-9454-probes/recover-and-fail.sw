-- Tidying up and failing again with another message: `Fail.recover` can't, since its function may not fail.
import Std (Fail, Text)

def risky (): {Fail} Text := Fail.fail "low"

def outer (): {Fail} Text := Fail.recover (why => Fail.fail "outer: ${why}") (() => risky ())

-- What works: a value in between.
def outer2 (): {Fail} Text := match Fail.toResult (() => risky ()) with
  | Ok text => text
  | Err why => Fail.fail "outer: ${why}"
