-- `Each` is the ability for searches and choice. `each` picks one element of
-- a list, `require` drops the choices that don't fit, and `Each.collect`
-- gathers every combination that survives. The picks can be made in helper
-- functions, which a list comprehension (the next page) can't do; to build
-- a list from other lists in one place, a comprehension is shorter.
import Std (Each, List)
import Std.Each (each, require)

def pairsSummingTo (n: Nat): List (Nat, Nat) := Each.collect (() =>
  let a := each (1 ..= n)
  let b := each (a ..= n)
  require (a + b == n)
  (a, b))

test "pairs" := pairsSummingTo 5 == [(1, 4), (2, 3)]
