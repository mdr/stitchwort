-- expect-error: E-REFL
-- At `Float`, `0.1 + 0.2` is the double the checker computes, not 0.3;
-- doubles are shown as their literals. (With nothing saying the type, the
-- decimals are `Rat`s and the statement is true.)
import Std (Float)

theorem notPointThree: (0.1 + 0.2: Float) = 0.3 := byComputing
