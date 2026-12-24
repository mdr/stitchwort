-- A section passed where nothing says yet what is expected (SW-8115), as a
-- lambda may be (lambda-unknown-type-builder.sw): `Builder.of` takes a
-- value of any type, and only the `.with` piped after it says what the
-- section takes. The first two are given both ways: the two have the same
-- term.

import Std (List, Nat, Text)

type Builder (f: Type) = { made: f, count: Nat }

def Builder.of (make: f): Builder f := { made = make, count = 0 }

def Builder.with (builder: Builder (a → f)) (x: a): Builder f := { made = builder.made x, count = builder.count + 1 }

type Item = { label: Text, weight: Nat }

def item: Item := { label = "box", weight = 7 }

def weightWritten: Builder Nat := Builder.of [f := Item → Nat] (.weight) |> .with item

def weight: Builder Nat := Builder.of (.weight) |> .with item

test "a field's section, its record from what is piped after" := weight.made == 7 ∧ weightWritten.made == 7

def nextWritten: Builder Nat := Builder.of [f := Nat → Nat] (+ 1) |> .with 4

def next: Builder Nat := Builder.of (+ 1) |> .with 4

test "an operator's section" := next.made == 5 ∧ nextWritten.made == 5

def firstTwo: Builder (List Nat) := Builder.of (.take 2) |> .with [1, 2, 3]

test "a method's section" := firstTwo.made == [1, 2]
