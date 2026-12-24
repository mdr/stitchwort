-- A dot call that leaves its default out, as a line of a block: does it run? By name it does.
import Std (Fail, IO, List, Nat)

type Box = { n: Nat }

def Box.check (box: Box) (limit: Nat := 0): {Fail} () := if box.n > limit then Fail.fail "too big" else ()

def Box.say (box: Box) (label: Text := "box"): {IO} () := IO.print "${label} ${box.n}"

def Box.bump (box: Box) (by: Nat := 1): {Fail} Box := if by == 0 then Fail.fail "no bump" else { n = box.n + by }

def byDot (box: Box): {Fail} Nat :=
  box.check
  box.n

def byName (box: Box): {Fail} Nat :=
  Box.check box
  box.n

def byDotGiven (box: Box): {Fail} Nat :=
  box.check (limit := 0)
  box.n

def plainLet (box: Box): {Fail} Nat :=
  let next := box.bump
  next.n

def inLambda (boxes: List Box): {Fail} List Nat := boxes.map (b => b.bump) |> .map (.n)

def section (boxes: List Box): {Fail} List Nat := boxes.map (.bump) |> .map (.n)

def main(): {IO} () :=
  let box: Box := { n = 5 }
  box.say
  Box.say box
  box.say (label := "given")
  IO.print
    "${Fail.orElse 99 (() => byDot box)} ${Fail.orElse 99 (() => byName box)} ${Fail.orElse 99 (() => byDotGiven box)}"
  IO.print
    "${Fail.orElse 99 (() => plainLet box)} ${Fail.orElse [] (() => inLambda [box])} ${Fail.orElse [] (() => section [box])}"
