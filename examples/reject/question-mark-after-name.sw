-- A name can't end in `?`: this is `xs.get ? 0`, with a `?` left open (SW-9416).
-- expect-error: E-NOT-A-FUNCTION
import Std (List, Nat, Option)

def first (xs: List Nat): Option Nat := xs.get? 0
