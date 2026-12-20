namespace Probe

import Std (Show, Nat, Text, List, Function)

def two: Nat := 2

theorem mulOne ∀ (n: Nat): n * 1 = n := Nat.mulOne n

def len: Nat := Text.length "abc" + List.length [1]

def comp: Nat -> Nat := Function.compose (n => n + 1) (n => n + 2)

def hi: {IO} () := IO.print "hi"

def showIt: Show Nat := Show.fromText (n => "n")
