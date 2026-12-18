-- expect-error: E-UNKNOWN-FIELD
-- A theorem and a function are both close to the misspelt dot name: the
-- theorem is a proof, not a value to use, so the function is suggested.

import Std (Nat)

type Meter = { v: Nat }

theorem Meter.scaleLe ∀ (m: Meter): m.v ≤ m.v := Nat.leRefl m.v

def Meter.scaleUp (m: Meter): Nat := m.v

def reading (m: Meter): Nat := m.scaleLw
