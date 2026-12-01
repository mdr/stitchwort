-- expect-error: E-ARITHMETIC
-- Five disjunctions need 31 splits to cover all 32 cases. The innermost
-- 16 close at once and cost nothing, but the other 15 are more than
-- `arithmetic` makes; the message says so.
import Std (Nat)

theorem tooMany (a: Nat) (b: Nat) (c: Nat) (d: Nat) (e: Nat)
    (ha: (a == 0 || a == 1) = True) (hb: (b == 0 || b == 1) = True)
    (hc: (c == 0 || c == 1) = True) (hd: (d == 0 || d == 1) = True)
    (he: (e == 0 || e == 1) = True): a + b + c + d + e <= 5 := arithmetic
