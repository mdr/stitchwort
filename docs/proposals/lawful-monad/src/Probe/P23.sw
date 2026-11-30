namespace Probe.P23

import Std (Option, List)
import Probe.Monad (Monad, optionMonad, listMonad)

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

def quarter (m: Monad (a => Option a)) (n: Nat): Option Nat := m.flatMap (half n) half

def quarterO (n: Nat): Option Nat := optionMonad.flatMap (half n) half

-- How does the goal print the instance's flatMap? (deliberately unfinished proofs)
theorem goalShape ∀ (n: Nat) (h: half n = None): quarterO n = None := ?

theorem goalShape2 ∀ (n: Nat) (h: half n = None): optionMonad.flatMap (half n) half = None := ?

theorem goalShape3 ∀ (xs: List Nat): listMonad.flatMap xs (x => listMonad.pure x) = xs := ?

theorem goalGeneric ∀ [f: Type → Type] (m: Monad f) (x: f Nat): m.flatMap (m.pure 1) (y => m.pure (y + 1)) = m.pure 2 :=
  ?

-- rewrite with a law at an instance
theorem useLaw ∀ (x: Option Nat): Option.flatMap (Option.flatMap x (y => Some y)) (y => Some y) = x :=
  rewrite optionMonad.flatMapPure x then optionMonad.flatMapPure x
