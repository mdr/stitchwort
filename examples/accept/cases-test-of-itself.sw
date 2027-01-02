-- A split of `if x = y` over a type known only to have `DecEq`: where the sides
-- are the same, or a hypothesis says so, the "no" case can't be, and where a
-- hypothesis says they differ, the "yes" case (SW-9415).
import Std (DecEq)

def same [auto eq: DecEq a] (x y: a): Bool := if x = y then True else False

theorem sameRefl ∀ [auto eq: DecEq a] (x: a): same x x = True := cases

theorem sameOf ∀ [auto eq: DecEq a] (x y: a) (equal: x = y): same x y = True := cases

theorem sameOfBoth ∀ [auto eq: DecEq a] (x y z: a) (one: x = y) (two: y = z): same x z = True := cases

theorem notSame ∀ [auto eq: DecEq a] (x y: a) (differ: x ≠ y): same x y = False := cases

def bothSame [auto eq: DecEq a] (x y z: a): Bool := if x = y ∧ y = z then True else False

theorem bothSameRefl ∀ [auto eq: DecEq a] (x: a): bothSame x x x = True := cases

theorem differs ∀ [auto eq: DecEq a] (x: a) (no: (x == x) = False): 0 = 1 := cases
