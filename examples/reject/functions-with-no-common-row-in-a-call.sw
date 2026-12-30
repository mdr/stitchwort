-- expect-error: E-TYPE-MISMATCH
-- No row holds the ability at both types, so the list can't be wider. The
-- error is the argument's, whatever trying the two arguments the other way
-- round met (SW-8890).
import Std (Nat, State, Text)

def readNat (n: Nat): {State Nat} Nat := State.get () + n

def readText (n: Nat): {State Text} Nat := (State.get (): Text).length + n

def natText (t: Text): {State Nat} Text := "${t}${(State.get (): Nat)}"

def after [r: Std.Effect.Effects] (first: Text → {r} Text) (next: Nat → {r} Nat): Nat → {r} Nat := next

def both (): Nat :=
  let reads := [readNat, after natText readText]
  reads.length
