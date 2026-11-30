namespace Probe.P35

import Std (Option, IO)
import Probe.Monad (Monad, optionMonad, listMonad)

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

def quarterGeneric [f: Type → Type] (m: Monad f) (h: Nat → f Nat) (n: Nat): f Nat := m.flatMap (h n) h

def quarterDirect (n: Nat): Option Nat := (half n).flatMap half

def quarterDict (n: Nat): Option Nat := optionMonad.flatMap (half n) half

def main(): {IO} () :=
  IO.print "${quarterGeneric optionMonad half 8} ${quarterDirect 8} ${quarterDict 8}"
