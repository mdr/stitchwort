-- expect-error: E-INSTANCE-UNKNOWN-TYPE
-- expect-error: E-INSTANCE-UNKNOWN-TYPE
-- The value to annotate is the lambda's body, so the note writes it with the
-- lambda's variables, though the instance is wanted outside it (SW-8699: the
-- first panicked, and the second named `m`).
import Std (List, Nat)

type Both (a: Type) (n: Nat) = { xs: List a, same: n = n }

def Both.none [a: Type] (n: Nat): Both a n := { xs = [], same = byComputing }

def useBoth [a: Type] [auto Ord a] (k: Nat) (f: (x: Nat) → Both a x): Nat := k

def useList [a: Type] [auto Ord a] (k: Nat) (f: Nat → List a → List a): Nat := k

def dependent (n: Nat): Nat := useBoth n (x => Both.none x)

def plain (m: Nat): Nat := useList m (x zs => zs)
