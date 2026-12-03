-- expect-error: E-UNKNOWN-NAME
-- A size after `where` is written in the bounded function's parameters, by
-- name. `quadruple` is point-free and its type doesn't name its argument,
-- so `howMany` is no name here; `def quadruple: (howMany: Nat) → Nat` gives it
-- one.
import Std (Cost, Function, Nat)
import Std.Cost (O)

def double (n: Nat): Nat := n + n

def quadruple: Nat → Nat := double ∘ double

theorem quadrupleLinear: quadruple.time ∈ O (n) where n := howMany := Cost.ofLe _ _ 1 8 (count => ?)
