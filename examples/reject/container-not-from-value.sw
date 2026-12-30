-- expect-error: E-TYPE-MISMATCH
-- A type of two arguments could be `f a` over either, so a value of one doesn't
-- say what `f` is; and a number is no type for `a` (SW-5313).
import Std (Map, Nat, Result, Text)

def one [f: Type → Type] [a: Type] (x: f a): Nat := 1

type Below (n: Nat) = | MkBelow (value: Nat)

def ofResult (r: Result Nat Text): Nat := one r

def ofBelow (b: Below 3): Nat := one b
