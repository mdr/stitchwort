-- expect-error: E-TYPE-MISMATCH
-- In the arm, `h` is refined to `True = True`, so the argument `h` written
-- to `k (f c)` is carried back along the `match`'s equation `e` to the
-- `f c = True` that `k` wants. The call's type still differs from the goal,
-- and the message shows the carried argument as `h transported along e`,
-- not as the transport term the compiler built (SW-1680, SW-1940). The
-- source writes no transport itself, so the snapshot sweep
-- `only_source_written_j_is_shown_as_j` holds this output to that.
import Std (Nat, Bool, Eq, Void)

def pick (b: Bool) (h: b = True): Nat := match b with
  | True => 0

theorem wrongGoal ∀ (f: Nat → Bool) (c: Nat) (h: f c = True) (k: ∀ (b: Bool) (e: b = True) => pick b e = 0): 5 = 1 :=
  match e: f c with
    | True => k (f c) h
    | False => Void.impossible (Bool.falseNotTrue h)
