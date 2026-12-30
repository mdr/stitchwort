-- expect-error: E-GUARD-ARMS
-- `Fin 0` has no values, so what is wrong with the `()` isn't its type but that
-- it is below the arm with a condition: above it, it checks (SW-9216).
import Std (Fin, Nat)

def least (b: Bool) (v: (Nat, Fin 0)): Nat := match v with
  | (n, _) if b => n
  | (_, ())
