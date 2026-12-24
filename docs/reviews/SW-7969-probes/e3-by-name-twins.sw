-- Dot calls the unfixed compiler accepts, one to a definition: which hashes move with SW-7994?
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

def plainLetN (box: Box): {Fail} Nat :=
  let next := Box.bump box
  next.n

def pairLetN (box: Box): {Fail} Nat :=
  let pair := Box.twice box seven
  pair.fst + pair.snd.n

def asLineN (box: Box): {Fail} Nat :=
  Box.bump box
  box.n

def inLambdaN (boxes: List Box): {Fail} List Box := boxes.map (b => Box.bump b)

def midWholeN (box: Box): {Fail} Nat :=
  let m := Box.mid box seven
  m + 1

def stagedLetN (box: Box): {Fail} Nat :=
  let stage := Box.staged box
  stage 1
