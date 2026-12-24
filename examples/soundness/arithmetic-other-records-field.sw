-- expect-error: E-ARITHMETIC

import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

-- `arithmetic` reads the proof fields of the records in scope: `a.low ≤
-- a.high` and `b.low ≤ b.high`. Neither says anything about `a` against
-- `b`: one record's fact must not be read as the other's.
theorem across ∀ (a b: Span): a.low ≤ b.high := arithmetic
