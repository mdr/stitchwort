-- expect-error: E-TYPE-MISMATCH
-- Both ends of a range over a `new` type are that type: a bare number
-- isn't a `Minute`, and the note names the constructor (D3833).
import Std (List, Nat)

type Minute = new Nat

def span (a: Minute): List Minute := a ..< 5
