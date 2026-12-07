-- expect-error: E-TYPE-MISMATCH
-- A mismatch shows an equation with both sides computed (`kn 1 = 1` as
-- `1 = 1`); a note gives the equation as written (SW-3241).
def kn: Nat → Nat
  | 1 => 1
  | _ => 0

theorem badNum: kn 1 = 2 := kn.eq1
