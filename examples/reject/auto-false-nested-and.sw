-- expect-error: E-AUTO-FALSE
-- A false test with `&&` nested on the left is shown with its operators, also
-- where an operand has computed to `True` (SW-7819).
import Std (Bool, Nat)

def between (n: Nat) [auto ok: ((n > 1 && n < 9) && n != 5) = True]: Nat := n
def outside (n: Nat) [auto ok: ((n < 2 || n == 7) && n != 5) = True]: Nat := n
def ready (flag: Bool) [auto ok: (((flag && True) && True) && True) = True]: Bool := flag

def five: Nat := between 5
def three: Nat := outside 3
def notReady: Bool := ready False
