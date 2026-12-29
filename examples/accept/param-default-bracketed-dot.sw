-- A dot call in brackets is finished, as one by the function's name is: the
-- parameters with defaults that it leaves out are filled, and what comes
-- after the brackets goes to its result (SW-8058).
import Std (Fail, List, Nat)

type Box = { note: Nat }

def Box.scaled (box: Box) (by: Nat) (plus: Nat := 1): Nat → Nat := n => n * by + plus + box.note
def Box.checked (box: Box) (by: Nat) (plus: Nat := 1): Nat → {Fail} Nat := n =>
  if n == 0 then Fail.fail "zero" else n * by + plus + box.note
def Box.middle (box: Box) (scale: Nat := 2) (n: Nat): Nat := scale * n + box.note

def dotted (box: Box): Nat := (box.scaled 3) 4
def byName (box: Box): Nat := (Box.scaled box 3) 4
def given (box: Box): Nat := (box.scaled 3 (plus := 5)) 4
def twice (box: Box): Nat := ((box.scaled 3)) 4
def asArgument (box: Box): Nat := Nat.add ((box.scaled 3) 4) 1
def inLambda (boxes: List Box): List Nat := boxes.map (box => (box.scaled 3) 4)
def between (box: Box): Nat := (box.middle) 4

theorem sameCall ∀ (box: Box): dotted box = byName box := byComputing
theorem dottedRuns: dotted { note = 10 } = 23 := byComputing
theorem givenRuns: given { note = 10 } = 27 := byComputing
theorem twiceRuns: twice { note = 10 } = 23 := byComputing
theorem betweenRuns: between { note = 10 } = 18 := byComputing

-- A result that performs.
def performing (box: Box): {Fail} Nat := (box.checked 3) 4
def performingLet (box: Box): {Fail} Nat :=
  let n := (box.checked 3) 4
  n + 1

test "performing" := Fail.orElse 0 (() => performing { note = 10 } + performingLet { note = 10 }) == 47

-- A pipe into a lambda whose method performs, as `boxes.map (b => b.opened)`.
def Box.opened (box: Box): {Fail} Nat := if box.note == 0 then Fail.fail "empty" else box.note

def piped (box: Box): {Fail} Nat := box |> (b => b.opened)
def pipedLet (box: Box): {Fail} Nat :=
  let n := box |> (b => b.opened)
  n + 1

test "piped" := Fail.orElse 0 (() => piped { note = 10 } + pipedLet { note = 10 }) == 21
