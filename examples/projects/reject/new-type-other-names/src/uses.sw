namespace Uses

import Counts (Hidden as Secret, Voter as Elector, double as twofold)

def hidden: Secret := Secret 3

def hiddenInFull: Secret := Counts.Hidden 3

def text: Elector := Elector "x"

def twice: Elector := Elector 3 4

def itsBase: Nat := Elector 3

def aCase (elector: Elector): Nat :=
  match elector with
    | Elector 0 => 1

def noSuchField: Elector := Elector (weight := 3)

def notGiven: Elector := Elector

def twoFields: Elector → Nat
  | Elector n m => n

def aFunction: Nat := twofold 3 4
