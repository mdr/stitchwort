-- expect-error: E-TYPE-MISMATCH
-- A declaration's type takes its literals' defaults before the body is
-- checked, so the `1.5` in the type is a `Rat`, not the body's `Float`; the
-- mismatch says so and points at the literal (SW-6244).
import Std (Decidable, Float)

def same: Decidable (1.5 = 1.5) := Float.decEq 1.5 1.5
