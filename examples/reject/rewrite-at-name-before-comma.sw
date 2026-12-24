-- expect-error: E-PARSE
-- `at` is a variable here, but after a rule it is the rewrite keyword, and
-- no hypothesis starts with a comma: the message says to bracket it.
import Std (Nat)

theorem atName (at n: Nat) (h: at = n): at + 0 = n := rewrite Nat.addZero at, h
