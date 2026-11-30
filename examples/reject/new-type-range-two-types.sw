-- expect-error: E-TYPE-MISMATCH
-- A range's ends are one type: a `Minute` and a `Second` don't make one.
import Std (List, Nat)

type Minute = new Nat
type Second = new Nat

def span (a: Minute) (b: Second): List Minute := a ..< b
