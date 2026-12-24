-- A lambda or a section as an item of a list whose type nothing has said
-- yet (SW-8115): inferred from its body, as an argument is
-- (lambda-unknown-type-builder.sw), and it says the type of the items after
-- it. Each definition is given both ways: the two have the same term.

import Std (List, Nat, Text)

def appliedWritten (n: Nat): List Nat :=
  let steps := [(x: Nat) => x + 1, (y: Nat) => y * 2]
  steps.map (step => step n)

def applied (n: Nat): List Nat :=
  let steps := [x => x + 1, y => y * 2]
  steps.map (step => step n)

test "each step given its argument later" := applied 5 == [6, 10] ∧ appliedWritten 5 == [6, 10]

type Item = { label: Text, weight: Nat, count: Nat }

def item: Item := { label = "box", weight = 7, count = 2 }

def readWritten (from: Item): List Nat :=
  let reads := [(.weight: Item → Nat), (.count)]
  reads.map (read => read from)

def read (from: Item): List Nat :=
  let reads := [(.weight), (.count)]
  reads.map (read => read from)

test "sections" := read item == [7, 2] ∧ readWritten item == [7, 2]
