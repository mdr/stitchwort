-- expect-error: E-TYPE-MISMATCH
-- A mistake inside one end of a range over a `new` type is reported as
-- itself, not as a problem with the range (D3833).
import Std (List, Nat)

type Minute = new Nat

def span (m: Minute): List Minute := (Minute 1 + true) ..< m
