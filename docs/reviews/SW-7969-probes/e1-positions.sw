-- (a, d) A dot call that leaves a trailing default out, in every position I could think of: which does the unfixed compiler accept, and does the fixed one accept each of those?
import Std (Fail, IO, List, Nat)

type Box = { n: Nat }

type Wrap = { box: Box, extra: Nat }

def Box.bump (box: Box) (by: Nat := 1): {Fail} Box := if by == 0 then Fail.fail "no bump" else { n = box.n + by }

def Box.twice (box: Box) (body: () → {Fail} Nat) (tries: Nat := 3): {Fail} (Nat, Box) :=
  if tries == 0 then Fail.fail "no tries" else (body () * 2, { n = box.n + tries })

-- Pure, with a default.
def Box.pure (box: Box) (by: Nat := 1): Box := { n = box.n + by }

def seven(): {Fail} Nat := 7

def lastLine (box: Box): {Fail} Box := box.bump

def lastLineTwice (box: Box): {Fail} (Nat, Box) := box.twice seven

def fieldOfResult (box: Box): {Fail} Nat := box.bump.n + 1

def chained (box: Box): {Fail} Nat := box.bump.bump.n

def inTuple (box: Box): {Fail} (Box, Nat) := (box.bump, 1)

def inList (box: Box): {Fail} List Box := [box.bump, box]

def inRecord (box: Box): {Fail} Wrap := { box = box.bump, extra = 1 }

def inIf (box: Box): {Fail} Nat := if box.bump.n == 2 then 1 else 0

def inMatch (box: Box): {Fail} Nat := match box.twice seven with | (doubled, _) => doubled

def inText (box: Box): {Fail} Text := "${(box.bump).n}"

def typedLet (box: Box): {Fail} Nat :=
  let next: Box := box.bump
  next.n

def plainLet (box: Box): {Fail} Nat :=
  let next := box.bump
  next.n

def asLine (box: Box): {Fail} Nat :=
  box.bump
  box.n

def inLambda (boxes: List Box): {Fail} List Box := boxes.map (b => b.bump)

def section (boxes: List Box): {Fail} List Box := boxes.map (.bump)

def thunk (box: Box): Nat := Fail.orElse 0 (() => (box.twice seven).fst)

def thunkWhole (box: Box): Box := Fail.orElse box (() => box.bump)

def comparison (box: Box): {Fail} Bool := box.bump.n == box.n + 1

def purePair (box: Box): (Box, Nat) := (box.pure, box.pure.n)

def pureLet (box: Box): Nat :=
  let next := box.pure
  let { n } := box.pure (by := 2)
  next.n + n

def piped (box: Box): {Fail} Nat := (box |> .bump |> .bump (by := 2)).n

def asArgument (box: Box): {Fail} Nat := Box.n box.bump + Box.n (box.bump (by := 2))
