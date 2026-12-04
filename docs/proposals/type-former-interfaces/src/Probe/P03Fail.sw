namespace Probe.P03Fail

import Std (Set, Map, Option, List)
import Probe.P02 (ToListI, optionI, spreadI)

-- Expected failures. (1) transporting along `d.item = Nat` needs `J` at Type 1.
def sumGeneric [c: Type] (d: ToListI c) (same: d.item = Nat) (e: c): Nat :=
  let r := J (t _ => List t → Nat) (xs => xs.foldLeft 0 (a b => a + b)) same.flipped
  r (d.toList e)

-- (2) A genuine mismatch (Nat vs Text), shown with the field unreduced.
def wrong (o: Option Nat): List Text := spreadI optionI o
