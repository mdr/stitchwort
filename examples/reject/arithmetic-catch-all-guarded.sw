-- expect-error: E-ARITHMETIC
-- An arm with a condition rules nothing out: the last arm is also taken for 10,
-- where `early` is false.
import Std (Bool, Nat)

def notTen (n: Nat) [ok: n ≠ 10]: Nat := n

def guarded (early: Bool) (n: Nat): Nat := match n with
  | 10 if early => 0
  | _ => notTen n [ok := arithmetic]
