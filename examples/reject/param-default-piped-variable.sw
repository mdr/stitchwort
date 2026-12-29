-- expect-error: E-DEFAULT-POSITIONAL
-- A variable piped into a method's call goes where a literal does: an argument
-- after the header's parameters, with a default left out, is the error,
-- in brackets or not, in a function that performs or not (SW-9119).
import Std (Fail, List, Nat)

type Box = { note: Nat }

def Box.scaled (box: Box) (by: Nat) (plus: Nat := 1): Nat → Nat := n => n * 100 + by * 10 + plus + box.note
def Box.checked (box: Box) (by: Nat) (plus: Nat := 1): Nat → {Fail} Nat := n =>
  if n == 0 then Fail.fail "zero" else n * 100 + by * 10 + plus + box.note
def first: Box := { note = 5 }

def literal (box: Box): Nat := 4 |> box.scaled 3
def variable (box: Box) (n: Nat): Nat := n |> box.scaled 3
def bracketed (box: Box) (n: Nat): Nat := n |> (box.scaled 3)
def ofADefinition (n: Nat): Nat := n |> first.scaled 3
def inALambda (boxes: List Box) (n: Nat): List Nat := boxes.map (box => n |> box.scaled 3)
def performs (box: Box) (n: Nat): {Fail} Nat := n |> (box.checked 3)
