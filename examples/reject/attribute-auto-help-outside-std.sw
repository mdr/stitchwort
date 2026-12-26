-- expect-error: E-ATTRIBUTE
-- `@[auto.help]` adds what to write instead to the error of a call. Only the
-- standard library uses it.

import Std (Nat)

@[auto.help "write another number"]
def positive (n: Nat) [auto ok: n ≠ 0]: Nat := n
