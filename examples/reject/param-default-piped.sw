-- expect-error: E-DEFAULT-POSITIONAL
-- A value piped into a call is its first argument, also where the call is in
-- brackets: the note says to write it after them, not to add them (SW-9117).
import Std (Nat)

def scaler (base: Nat) (factor: Nat := 1): Nat → Nat := x => base * factor + x

def written: Nat := (scaler 5) 3
def piped (n: Nat): Nat := n |> (scaler 5)
def pipedLiteral: Nat := 3 |> (scaler 5)
def pipedBare: Nat := 3 |> scaler 5
