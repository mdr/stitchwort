namespace Uses

import Counts (Hidden as Secret, Voter as Elector)

def hidden: Secret := Secret 3

def hiddenInFull: Secret := Counts.Hidden 3

def text: Elector := Elector "x"

def twice: Elector := Elector 3 4

def itsBase: Nat := Elector 3

def aCase (elector: Elector): Nat :=
  match elector with
    | Elector 0 => 1
