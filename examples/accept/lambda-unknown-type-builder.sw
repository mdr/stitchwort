-- A lambda passed where nothing says yet what is expected (SW-7992):
-- `Builder.of` takes a value of any type `f`, and only the `.with`s piped
-- after it say that `f` is a function and what it takes. The lambda's
-- parameters' types are unknowns until then, as a `let`-bound lambda's
-- are, so they needn't be written. Each definition is given both ways:
-- the two have the same term.

import Std (List, Nat, Text)

type Builder (f: Type) = { made: f, count: Nat }

def Builder.of (make: f): Builder f := { made = make, count = 0 }

def Builder.with (builder: Builder (a → f)) (x: a): Builder f := { made = builder.made x, count = builder.count + 1 }

type Point = { x: Nat, name: Text }

def written: Builder Point := Builder.of ((x: Nat) (name: Text) => { x, name }) |> .with 1 |> .with "a"

def unwritten: Builder Point := Builder.of (x name => { x, name }) |> .with 1 |> .with "a"

test "a record made from what the pipes give" := unwritten.made == { x = 1, name = "a" } ∧ unwritten.count == 2

test "as with the types written" := unwritten.made == written.made

-- The parameter's type comes from a field of what is piped in.
type Item = { label: Text, weight: Nat }

def item: Item := { label = "box", weight = 7 }

def heavyWritten: Builder Bool := Builder.of ((i: Item) (limit: Nat) => i.weight > limit) |> .with item |> .with 5

def heavy: Builder Bool := Builder.of (i limit => i.weight > limit) |> .with item |> .with 5

test "a field of a parameter whose type a later pipe gives" := heavy.made ∧ heavy.made == heavyWritten.made

-- Bound with `let`, where nothing is expected of the call at all.
def sum: Nat :=
  let adder := Builder.of (a b => a + b)
  (adder |> .with 2 |> .with 3).made

test "bound first, given its values later" := sum == 5

-- A fold's step chosen before the list is known.
def same (x: a): a := x

def total (xs: List Nat): Nat :=
  let step := same (acc x => acc + x)
  xs.foldLeft 0 step

test "a function passed through a generic one" := total [1, 2, 3] == 6
