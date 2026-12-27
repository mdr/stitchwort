-- expect-error: E-UNKNOWN-NAME
-- A type's variables are its parameters, which it has to declare; no name of
-- one letter in the library is offered for one (SW-8732).
import Std (List, Nat)

type Box = { items: List a }

type Two (a: Type) = | One (it: a) | Other (it: b)

def lost (n: Nat): Nat := a + n
