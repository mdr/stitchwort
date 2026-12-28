-- expect-error: E-UNKNOWN-FIELD
-- An `if` or a guard whose condition is wrong: the mistakes in its branches, and in the arms below it, are told too, by one more look at a definition that has failed (SW-8920). Before, each was told only once the condition was right.
import Std (List, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

def both (n: Nat): Nat := if n.nope then n + "a" else n + "b"

def chained (n: Nat): Nat :=
  if n.nope then n + "a"
  else if n + 1 then 2
  else nothing

def guards (n: Nat): Nat := match n with
  | k if k.nope => k + "a"
  | 0 => n + "b"
  | _ => 2

def performing (n: Nat): {Ask} Nat := if Ask.ask () < "a" then n + "a" else Ask.ask () + "b"

def named (n: Nat): Nat := if h: n < "a" then n + "a" else n + "b"

-- In a proof, only what is wrong whatever the condition says.
theorem proved ∀ (n: Nat): 0 <= n := if n.nope then Nat.zeroLe nothing else n
