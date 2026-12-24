-- Shape (ii): the result of a dot call that leaves out a default, bound whole and used by fields.
import Std (Fail, IO, Nat)

type Box = { n: Nat }

def Box.twice (box: Box) (body: () → {Fail} Nat) (tries: Nat := 3): {Fail} (Nat, Box) :=
  if tries == 0 then Fail.fail "no tries" else (body () * 2, { n = box.n + tries })

def seven(): {Fail} Nat := 7

def byDot (box: Box): {Fail} Nat :=
  let pair := box.twice seven
  pair.fst + pair.snd.n

def byName (box: Box): {Fail} Nat :=
  let pair := Box.twice box seven
  pair.fst + pair.snd.n

def byDotGiven (box: Box): {Fail} Nat :=
  let pair := box.twice seven (tries := 3)
  pair.fst + pair.snd.n

theorem same ∀ (box: Box): byDot box = byName box := byComputing

def main(): {IO} () := IO.print "${Fail.orElse 0 (() => byDot { n = 1 })}"
