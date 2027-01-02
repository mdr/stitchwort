-- `x = x` in an `if` over a type that is only known to have `DecEq`.
import Std (DecEq)

def same [auto eq: DecEq a] (x y: a): Bool := if x = y then True else False

theorem sameRefl ∀ [auto eq: DecEq a] (x: a): same x x = True := cases

theorem sameReflComputing ∀ [auto eq: DecEq a] (x: a): same x x = True := byComputing

theorem sameReflFacts ∀ [auto eq: DecEq a] (x: a): same x x = True := byFacts

theorem sameOf ∀ [auto eq: DecEq a] (x y: a) (equal: x = y): same x y = True := cases

theorem sameReflByHand ∀ [auto eq: DecEq a] (x: a): same x x = True := rewrite DecEq.refl x
