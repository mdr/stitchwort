-- expect-error: E-TYPE-MISMATCH
-- Two quantities of different types don't add, even over the same number.
import Std (Nat)

type Seconds = new Nat with arithmetic
type Minutes = new Nat with arithmetic

def wait (s: Seconds) (m: Minutes): Seconds := s + m
