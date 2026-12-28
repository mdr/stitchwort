-- expect-error: E-UNKNOWN-NAME
-- The search for another way ends at the unknown name, before the inner `match`'s call is run, so `k` is still the computation. The guard on it is right and isn't told (SW-8933).
import Std (List, Nat)

ability Ask where
  ask: () → {Ask} Nat

def askPlus (n: Nat): {Ask} Nat := Ask.ask () + n

def guarded (c: Bool) (f: Nat → Nat) (xs: List Nat) (n: Nat): {Ask} Nat :=
  f (match (if c then askPlus else askPlus) n with
      | 0 => match (if c then askPlus else askPlus) n with
          | k if k < 3 => 1
          | _ => nothing
      | _ => xs)
