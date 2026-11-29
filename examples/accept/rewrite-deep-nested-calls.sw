-- `grow 50000` reads back folded as 50,000 calls of `List.map`, each on the
-- next. Whether a call computes at once looks through the call it matches
-- on, and that search walked the 50,000 on the stack: past the stack it
-- ended the process with no message, at 200,000 deep from `check` and at
-- 50,000 in a session with less stack (SW-5120).
import Std (Eq, List, Nat)

def grow: Nat → List Nat
  | Zero => [0]
  | Succ n => (grow n).map (x => x)

theorem inGoal ∀ (a: Nat) (e: a = 0) (h: grow 50000 = [0]): grow 50000 = [a] := rewrite e then h
