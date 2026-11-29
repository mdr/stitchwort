-- expect-warning: L-COMPREHENSION
-- Two or more `flatMap`s whose last lambda's body is any other list are a
-- comprehension with a spread result, `[for a in xs, b in ys => ..e]`: the
-- lint `comprehension` offers it, the same term. A single `flatMap`, and a
-- one-element list (a `map` written the long way), are left alone.
import Std (List, Nat)

def ends (xs ys: List Nat): List Nat := xs.flatMap (a => ys.flatMap (b => [a, b]))

def guarded (xs ys: List Nat): List Nat := xs.flatMap (a => ys.flatMap (b => if a < b then 0 ..< b else []))

def single (xs: List Nat): List Nat := xs.flatMap (a => [a, a])

def one (xs ys: List Nat): List Nat := xs.flatMap (a => ys.flatMap (b => [a + b]))
