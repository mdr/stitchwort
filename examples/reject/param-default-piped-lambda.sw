-- expect-error: E-DEFAULT-POSITIONAL
-- A lambda called in place, whose parameter's type is only its argument's: the
-- error is the one found with that type known, not that it isn't (SW-9127).
import Std (Nat)

type Box = { note: Nat }

def Box.scaled (box: Box) (by: Nat) (plus: Nat := 1): Nat → Nat := n => n * 100 + by * 10 + plus + box.note
def make (note: Nat): Box := { note }

def literal: Nat := (box => 4 |> box.scaled 3) (make 2)
def variable (n: Nat): Nat := (box => n |> box.scaled 3) (make 2)
def bracketed (n: Nat): Nat := (box => n |> (box.scaled 3)) (make 2)
