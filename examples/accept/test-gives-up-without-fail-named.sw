-- A test that may give up (`Abort`) is checked through
-- `Std.Fail.testOutcome`, which no source reference names: its library file
-- loads on demand, so a program that never names `Fail` still checks
-- (SW-7006).
import Std (Abort)

def mayStop (n: Nat): {Abort} Bool := n == 1

test "may give up, doesn't" := mayStop 1
