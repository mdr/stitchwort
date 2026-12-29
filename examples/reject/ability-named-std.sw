-- expect-error: E-STD-NAMESPACE
-- An ability named `Std` would add its operations to the library's namespace
-- (SW-7786).
import Std (Nat)

ability Std where
  ask: Nat → {Std} Nat
