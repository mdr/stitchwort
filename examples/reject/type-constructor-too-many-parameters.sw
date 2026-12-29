-- expect-error: E-TYPE-MISMATCH
-- A type of two parameters where a type constructor of one is wanted: which is
-- left open is said with a lambda, as for `Monad (Result Nat)`.
import Std (Monad)

type Shelf (a: Type) (b: Type) = { first: a, second: b }

def useShelf (m: Monad Shelf): Nat := 1

def usePlain (m: Monad Nat): Nat := 1
