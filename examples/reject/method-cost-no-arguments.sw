-- expect-error: E-CANNOT-INFER
-- A method that takes no arguments gives `M.cost` nothing to find the
-- instance from.
import Std (Add, Nat)

theorem zeroCost: (Add.zero.cost: Nat) = 0 := byComputing
