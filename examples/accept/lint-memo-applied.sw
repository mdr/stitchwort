-- expect-warning: L-MEMO-APPLIED
-- `Function.memoiseOn keys f x`, `Function.memoiseBelow n f x` and
-- `Function.memoise f x` build their table on every call, which costs more
-- than calling `f`. The lint `memo-applied` (a hint) says to bind the
-- memoised function once and call that.
import Std (Bool, Function, List, Nat)

def squareOn (n: Nat): Nat := Function.memoiseOn [1, 2, 3].toSet (k => k * k) n

def squareBelow (n: Nat): Nat := Function.memoiseBelow 100 (k => k * k) n

def negated (b: Bool): Bool := Function.memoise (x => !x) b

def piped (n: Nat): Nat := 100 |> Function.memoiseBelow (k => k * k) n

def inLoop (xs: List Nat): List Nat := xs.map (n => Function.memoiseBelow 100 (k => k * k) n)
