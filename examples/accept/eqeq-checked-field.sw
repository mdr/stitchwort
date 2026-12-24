-- Derived `==`, `<` and `T.ext` for types with a checked field: a proof of
-- any proposition about the data, not only of an equation (D4187, reopening
-- D179 of docs/proposals/interfaces.md §5.11). The proof is left out of the
-- comparison, and two values with the same data are equal whatever their
-- proofs: conversion treats two proofs of one proposition as equal
-- (docs/core.md, "Proof irrelevance").

import Std (List, Nat, Text)

-- A checked number: the proof is a conjunction.
type Weight = { grams: Nat, ok: 1 ≤ grams ∧ grams ≤ 30000 }

def light: Weight := { grams = 250, ok = (byComputing, byComputing) }
def heavy: Weight := { grams = 9000, ok = (byComputing, byComputing) }

test "weights" := light == { grams = 250, ok = (byComputing, byComputing) }
test "different weights" := light ≠ heavy
test "weights in order" := light < heavy && !(heavy < light)
test "a weight shown" := "${light}" == "{ grams = 250 }"

theorem sameGrams ∀ (a b: Weight) (same: a.grams = b.grams): a = b := Weight.ext a b same

-- A record holding one is compared by the `Weight`'s own `==`.
type Parcel = { label: Text, weight: Weight }

def parcel: Parcel := { label = "books", weight = heavy }

test "parcels" := parcel == { label = "books", weight = heavy }
test "parcels, weight differs" := parcel ≠ { label = "books", weight = light }
test "parcels in a list" := [parcel, parcel] == [parcel, parcel]

-- A proof by a proposition declared as a data type, which has two
-- different-looking proofs of one fact.
type Ascending: List Nat → Prop =
  | Empty: Ascending []
  | One (x: Nat): Ascending [x]

type Sorted = { items: List Nat, ok: Ascending items }

def one: Sorted := { items = [1], ok = One 1 }

test "a record with a proof" := one == one
test "a record with a proof, data differs" := one ≠ { items = [], ok = Empty }

-- Only proofs: every two values are equal.
type Facts = { two: 1 + 1 = 2, either: 1 ≤ 2 ∨ 2 ≤ 1 }

def left: Facts := { two = byComputing, either = Inl byComputing }

test "only proofs" := left == { two = byComputing, either = Inl byComputing }

theorem allFacts ∀ (a b: Facts): a = b := Facts.ext a b

-- An equation between functions, a type with no `==` of its own.
type Shifted =
  | MkShifted (n: Nat) (same: ((x: Nat) => x + n) = ((x: Nat) => n + x))
  | Unshifted

def sameShift (a b: Shifted): Bool := a == b

-- A proof about a type parameter asks nothing of the parameter: `Tagged`
-- needs `DecEq a` for `items` only, and `Phantom` needs none.
type Tagged (a: Type) = { items: List a, size: Nat, ok: items.length ≤ size }

test "a parameter" :=
  ({ items = ["a"], size = 3, ok = byComputing }: Tagged Text) == { items = ["a"], size = 3, ok = byComputing }

type Phantom (a: Type) = { count: Nat, ok: ∀ (x: a) => x = x }

def phantom: Phantom (Nat → Nat) := { count = 1, ok = x => byComputing }

test "no instance for the parameter" := phantom == phantom

-- An equation in a type that depends on another field (`List (Dial n)`),
-- and one over a parameter, which then needs no `DecEq` either.
type Dial (highest: Nat) = { position: Nat, inRange: position ≤ highest }

type Dials = { n: Nat, label: Text, ok: ([]: List (Dial n)) = [] }

def dials (n: Nat): Dials := { n, label = "a", ok = byComputing }

test "an equation in a type that depends on a field" := dials 1 == dials 1 && dials 1 < dials 2

type Listed (a: Type) = { count: Nat, ok: ([]: List a) = [] }

def listed: Listed (Nat → Nat) := { count = 1, ok = byComputing }

test "an equation over the parameter" := listed == listed && !(listed < listed)

theorem listedExt ∀ (x y: Listed (Nat → Nat)) (same: x.count = y.count): x = y := Listed.ext x y same

-- A proposition that mentions the type being declared. The two proofs
-- differ, and the values are equal all the same, by computing.
type Holds (a: Type): Prop = | Have (x: List a) | Lack

type Tree = | Tip | Node (n: Nat) (h: Holds Tree) (kids: List Tree)

test "a proof about the type itself" := Node 1 Lack [] == Node 1 (Have [Tip]) [] && Node 1 Lack [] ≠ Node 1 Lack [Tip]
test "its order" := Tip < Node 1 Lack [] && Node 1 Lack [] < Node 2 (Have []) []
test "shown" := "${Node 1 Lack []}" == "Node 1 []"

theorem differentProofs: Node 1 Lack [] = Node 1 (Have [Tip]) [] := byComputing

-- The same inside containers the type is nested in.
type Checked (a: Type) = { item: a, n: Nat, ok: 1 ≤ n ∧ n ≤ 9 }

type Nest = | Flat | Deep (c: Checked Nest)

def deep: Nest := Deep { item = Flat, n = 1, ok = (byComputing, byComputing) }

test "a container's checked field" := deep == deep && deep ≠ Flat && Flat < deep
test "a container shown" := "${deep}" == "Deep { item = Flat, n = 1 }"

type Kept (a: Type) = { item: a, n: Nat, ok: Holds a }

type Chain = | End | Link (c: Kept Chain)

def link: Chain := Link { item = End, n = 1, ok = Lack }

test "a container's proof about the type" := link == Link { item = End, n = 1, ok = Have [End] } && End < link
