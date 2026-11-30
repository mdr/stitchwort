namespace Probe.P38

import Std (Option)
import Probe.Monad (Monad, optionMonad)

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

def quarterGeneric [f: Type → Type] (m: Monad f) (h: Nat → f Nat) (n: Nat): f Nat := m.flatMap (h n) h

export def quarterDirect (n: Nat): Option Nat := (half n).flatMap half

export def quarterDict (n: Nat): Option Nat := quarterGeneric optionMonad half n
