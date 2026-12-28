-- expect-error: E-AUTO-STUCK
-- `n < 900` gives `n < 1000` by arithmetic, which `auto` does only where
-- `arithmetic`'s library is loaded: the error says how to bring it (SW-8772).
import Std (Nat)

def small (n: Nat) [auto h: n < 1000]: Nat := n

def use (n: Nat) (h: n < 900): Nat := small n
