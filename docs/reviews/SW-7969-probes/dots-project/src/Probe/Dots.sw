-- Dot calls the unfixed compiler accepts, one to a definition: which hashes move with SW-7994?
namespace Probe.Dots

import Std (Fail, List, Nat)

type Box = { n: Nat }

def Box.bump (box: Box) (by: Nat := 1): {Fail} Box := if by == 0 then Fail.fail "no bump" else { n = box.n + by }

def Box.twice (box: Box) (body: () → {Fail} Nat) (tries: Nat := 3): {Fail} (Nat, Box) :=
  if tries == 0 then Fail.fail "no tries" else (body () * 2, { n = box.n + tries })

def Box.mid (box: Box) (scale: Nat := 2) (body: () → {Fail} Nat): {Fail} Nat := box.n + scale * body ()

def Box.staged (box: Box) (first: Nat := 1): {Fail} (Nat → {Fail} Nat) :=
  if first == 0 then Fail.fail "zero" else (m: Nat) => if m == 0 then Fail.fail "m" else box.n + first + m

def Box.plain (box: Box) (body: () → {Fail} Nat): {Fail} Nat := box.n + body ()

def Box.pure (box: Box) (by: Nat := 1): Box := { n = box.n + by }

def seven(): {Fail} Nat := 7

-- A default left out.
def plainLet (box: Box): {Fail} Nat :=
  let next := box.bump
  next.n

def pairLet (box: Box): {Fail} Nat :=
  let pair := box.twice seven
  pair.fst + pair.snd.n

def asLine (box: Box): {Fail} Nat :=
  box.bump
  box.n

def inLambda (boxes: List Box): {Fail} List Box := boxes.map (b => b.bump)

def section (boxes: List Box): {Fail} List Box := boxes.map (.bump)

def midWhole (box: Box): {Fail} Nat :=
  let m := box.mid seven
  m + 1

def stagedLet (box: Box): {Fail} Nat :=
  let stage := box.staged
  stage 1

-- Every default given, or none to give.
def given (box: Box): {Fail} Nat :=
  let next := box.bump (by := 2)
  let (doubled, after) := box.twice seven (tries := 2)
  next.n + doubled + after.n + box.plain seven + box.mid seven (scale := 3)

def purePair (box: Box): (Box, Nat) := (box.pure, box.pure.n)

def pureLet (box: Box): Nat :=
  let next := box.pure
  let { n } := box.pure (by := 2)
  next.n + n

-- Really partial.
def partialValue (box: Box): (() → {Fail} Nat) → {Fail} (Nat, Box) := box.twice

def partialPlain (box: Box): (() → {Fail} Nat) → {Fail} Nat := box.plain

def partialMid (box: Box): (() → {Fail} Nat) → {Fail} Nat := box.mid

def partialMidNamed (box: Box): (() → {Fail} Nat) → {Fail} Nat := box.mid (scale := 5)

def methodValues (boxes: List Box): List ((() → {Fail} Nat) → {Fail} Nat) := boxes.map (.plain) ++ boxes.map (.mid)

def letPartial (box: Box): {Fail} Nat :=
  let later := box.twice
  let other := box.mid
  (later seven).fst + other seven
