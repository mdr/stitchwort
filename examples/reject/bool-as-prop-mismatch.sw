-- expect-error: E-TYPE-MISMATCH
-- With an unnamed `match`, the arm's `h: f c = True` is refined to
-- `True = True`, and the call to `k (f c) h` wants `f c = True` there.
-- Both sides of the mismatch are shown as `= True` equations: the expected
-- side is not shortened to `f c` while the found side keeps `True = True`
-- (SW-7179).
import Std (Nat, Bool, Eq, Void)

def pick (b: Bool) (h: b = True): Nat := match b with | True => 0

theorem wrongGoal ∀ (f: Nat → Bool) (c: Nat) (h: f c = True) (k: ∀ (b: Bool) (e: b = True) => pick b e = 0): 5 = 1 :=
  match f c with
    | True => k (f c) h
    | False => Void.impossible (Bool.falseNotTrue h)
