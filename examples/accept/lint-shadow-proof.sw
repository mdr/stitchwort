-- expect-warning: L-SHADOW
-- A lambda parameter that hides a local in a theorem's proof is left alone
-- (D3815): it restates a program's function or a statement's variables,
-- named as those are. A `let` in a proof and a lambda in a `def` still fire.
import Std (List, Nat)

def apply (f: Nat → Nat) (n: Nat): Nat := f n

theorem applySame ∀ (f: Nat → Nat) (n: Nat): apply f n = f n := byComputing

theorem lambdaInProof ∀ (n: Nat): apply (n => n + 1) n = n + 1 := applySame (n => n + 1) n

theorem letInProof ∀ (n: Nat): n = n :=
  let n := n
  byComputing

def lambdaInDef (n: Nat): List Nat := [1, 2].map (n => n + 1)

@[allow "fold"]
def lastOr (d: Nat) (xs: List Nat): Nat := match xs with
  | [] => d
  | [x, ..rest] => lastOr x rest

-- A `match induct` case names the call's arguments as the case has them:
-- `d` and `xs` again are left alone, and `n`, which the call isn't passed,
-- fires.
theorem inductCase ∀ (d: Nat) (xs: List Nat) (n: Nat): lastOr d xs + n = n + lastOr d xs :=
  match induct (lastOr d xs) with
    | eq1 d => arithmetic
    | eq2 d n xs _ => arithmetic
