-- expect-error: E-ABILITY
-- The row to add is written with an ability's pair argument bracketed once.
import Std (Throw)

def thrower (n: Nat): {Throw (Text, Nat)} Nat := Throw.throw ("x", n)

def bad (n: Nat): Nat := thrower n
