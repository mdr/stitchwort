-- expect-warning: L-NUMERAL-WRAPS
-- A numeral at `Mod n` is the ring's `ofNat k`, wrapped into 0 to n - 1, so
-- one at or past `n` is a smaller number than it looks. The hint
-- `numeral-wraps` names the value; `Mod.ofNat k` says the wrap is meant.
import Std (Mod)

def hour: Mod 12 := 15

def minutes: List (Mod 60) := [30, 75]

def back: Mod 7 := -10

test "they wrap" := hour == 3 ∧ minutes == [30, 15] ∧ back == 4
