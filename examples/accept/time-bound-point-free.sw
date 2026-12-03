-- A definition written point-free has a time function on the arguments of
-- the function it evaluates to. Its type names them, so a bound's `where`
-- can say what the sizes are: `n` here is `quadruple.time`'s `count`.
import Std (Cost, Function, Nat)
import Std.Cost (O)

def double (n: Nat): Nat := n + n

def quadruple: (count: Nat) → Nat := double ∘ double

theorem quadrupleTime ∀ (count: Nat): quadruple.time count ≤ 8 := byComputing

theorem quadrupleLinear: quadruple.time ∈ O (n) where n := count :=
  Cost.ofLe _ _ 1 8 (count => arithmetic [quadrupleTime count])

-- The same statement with the functions written out.
theorem quadrupleLinearLong: Cost.O (count => count) quadruple.time := quadrupleLinear
