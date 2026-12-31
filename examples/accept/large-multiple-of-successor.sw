-- A large number times one that is known to be a successor (SW-9265): its
-- value is a known number and the large number times the rest, in one step,
-- not one for each time.
import Std (Nat)

def left (n: Nat): Nat := match n with
  | 0 => 0
  | Succ _ => if 0 == 18446744073709551629 * n then 1 else 2

def right (n: Nat): Nat := match n with
  | 0 => 0
  | Succ _ => if 18446744073709551629 * n == 0 then 1 else 2

def beside (n m: Nat): Nat := match n with
  | 0 => 0
  | Succ _ => if m == 2097152 * n then 1 else 2

def atMost (n: Nat): Bool := 18446744073709551629 * (n + 3) <= 7

theorem oneMore ∀ (n: Nat): 18446744073709551629 * (n + 1) = 18446744073709551629 * n + 18446744073709551629 :=
  byComputing

theorem neverZero ∀ (n: Nat): (0 == 18446744073709551629 * (n + 1)) = False := byComputing

test "left" := left 3 = 2
test "beside" := beside 2 4194304 = 1
