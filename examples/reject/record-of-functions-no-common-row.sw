-- expect-error: E-TYPE-MISMATCH
-- `readNat` and `putText` have the same ability at two types, which no row
-- holds (SW-7737).
import Std (Effect, Nat, State, Text)

type Host (r: Effect.Effects) = {
  elapsed: () → {r} Nat,
  say: Text → {r} ()
}

def readNat (): {State Nat} Nat := State.get ()

def putText (line: Text): {State Text} () := State.put line

def host (): Nat :=
  let host: Host _ := { elapsed = readNat, say = putText }
  0
