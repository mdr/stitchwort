-- expect-error: E-AUTO-FALSE
-- A test asked to be `False` that is true (SW-7725): no part of it is
-- false, so no note names one.
namespace Probe
import Std (Bool, Nat)

def open (n: Nat): Bool := n > 2

def locked (n: Nat): Bool := n < 9

def quiet (n: Nat) [auto ok: (open n && locked n) = False]: Nat := n

def use: Nat := quiet 5
