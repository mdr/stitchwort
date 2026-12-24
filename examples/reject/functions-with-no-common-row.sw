-- expect-error: E-TYPE-MISMATCH
-- `readNat` and `readText` have the same ability at two types, which no row
-- holds: the first item gives the list its type (SW-8109).
import Std (Nat, State, Text)

def readNat (n: Nat): {State Nat} Nat := State.get () + n

def readText (n: Nat): {State Text} Nat := (State.get (): Text).length + n

def both (): Nat :=
  let reads := [readNat, readText]
  reads.length
