-- expect-error: E-REFL
-- A false `byComputing` equation on `Rat`s shows its sides as written: `3 / 4`
-- not `(Rat.ofNat 3).div (Rat.ofNat 4)`, and the computed values by D4005's
-- rule, `0.75` and `1/3`, not as records (docs/proposals/rat-literals.md §7).
import Std (Rat)

theorem quarters: (3 / 4: Rat) = 0.5 := byComputing

theorem thirds: (1 / 3: Rat) = 5 := byComputing
