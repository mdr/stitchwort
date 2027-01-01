-- expect-error: E-AUTO-NONE
-- Beside a `Bool`, `f != g` is the test, if something decides it. Nothing says
-- whether two functions are equal. (SW-9320)
import Std (Nat)

theorem apart (f g: Nat → Nat): (f != g) = True := byComputing
