-- expect-error: E-TYPE-MISMATCH
-- The equation proved for `J` is all literals, so its type isn't known
-- when `J` needs it (the decimals would be `Rat`s, not the `Float`s of `x`):
-- the error says to write the literal's type, not that this isn't an equation.
import Std (Float)

theorem lit (x: Float) (h: x = 0.5): x = 0.5 :=
  J (y w => x = y) h (byComputing: 0.5 = 0.5)
