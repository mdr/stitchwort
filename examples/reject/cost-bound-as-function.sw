-- expect-error: E-TYPE-MISMATCH
-- The bound in `f.time ∈ O (…)` is a number about `f`'s parameters, and
-- `Cost.ofLe`'s functions take those parameters as one tuple.
import Std (Nat, Cost)
import Std.Cost (O)

def add (weight xs: Nat): Nat := weight + xs

theorem asFunction: add.time ∈ Cost.O (weight xs => 1) := Cost.ofLe (weight xs => 1)

theorem proofAsFunction: add.time ∈ O (1) := Cost.ofLe (weight xs => 1)

theorem factAsFunction: add.time ∈ O (1) := Cost.ofLe _ _ 0 9 (weight xs => arithmetic [add.time])
