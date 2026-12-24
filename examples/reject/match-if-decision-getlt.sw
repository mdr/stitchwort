-- expect-error: E-MATCH-MOTIVE

-- The type's `if` uses the condition's proof in its first branch, so a
-- `match` on the condition that gives data can't generalise it (one in a
-- proof can: `examples/accept/match-if-decision-getlt.sw`). The error's note
-- names the cases of the function the type mentions.
import Std (List, Nat)

def pick (xs: List Nat) (position: Nat): Nat
    decreasing position
:=
  if position < xs.length then xs.getLt position
  else if position = 0 then 0
  else pick xs (position - 1)

type Labelled (n: Nat) = { label: Nat }

def labelled (xs: List Nat) (position: Nat):
    Labelled (if inside: position < xs.length then xs.getLt position else pick xs position) :=
  match fits: position < xs.length with
    | True => { label = 1 }
    | False => { label = 2 }
