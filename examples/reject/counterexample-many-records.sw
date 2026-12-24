-- expect-error: E-ARITHMETIC
-- Sixty records, none of them of size 0: the smallest inputs have total size
-- sixty, and the search goes straight to them, not through the ways of
-- sharing a smaller total among sixty records (SW-7876).
import Std (Nat)

type Ordered = { a: Nat, b: Nat, c: Nat, p: a ≤ b, q: b ≤ c }

theorem tooStrong ∀
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59: Ordered):
    x0.a + x1.b ≤ x2.c + 3 :=
  arithmetic
