-- expect-error: E-REFL
-- Numbers of hundreds of digits are shown by their ends, and by the digits
-- around where they differ if their ends are the same (SW-9185).
import Std (Nat)

theorem last: Nat.pow 2 2098 = Nat.pow 2 2098 + 1 := byComputing

theorem middle: Nat.pow 10 300 + Nat.pow 10 150 = Nat.pow 10 300 + 2 * Nat.pow 10 150 := byComputing

theorem inAList: [Nat.pow 2 298] = [Nat.pow 2 298 + 1] := byComputing
