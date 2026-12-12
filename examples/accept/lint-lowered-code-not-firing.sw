-- Sugar lowers to lambdas, `flatMap`s and `match`es that nobody wrote as such.
-- The lints that read a lambda's shape (method-section, compose, match-lambda,
-- match-some, matches, comprehension, fold, shadow, unused-pattern, ...) must
-- not fire on that code: every definition here is natural source, and the
-- lowered form of it would draw a hint if it had been written by hand.
import Std.Abort (need, toOption, orElse)
import Std (Abort, List, Nat, Option, Bool, Text, Set, Map)

type Person = { name: Text, age: Nat }

type Shape = | Circle (r: Nat) | Square (side: Nat) | Dot

def inc (n: Nat): Nat := n + 1

def double (n: Nat): Nat := n * 2

-- Comprehensions: one generator, nested calls on the variable, a guard,
-- several generators, a pattern generator, `some`, `let`, a spread result.
def mapped (xs: List Nat): List Nat := [for x in xs => double (inc x)]

def guarded (xs: List Nat): List Nat := [for x in xs, if x < 10 => inc x]

def several (xs ys: List Nat): List (Nat, Nat) := [for x in xs, y in ys => (x, y)]

def severalGuarded (xs ys: List Nat): List (Nat, Nat) := [for x in xs, y in ys, if x < y => (x, y)]

def pairs (ps: List (Nat, Nat)): List Nat := [for (a, b) in ps => a + b]

def firsts (xs: List (Option Nat)): List Nat := [for some Some x in xs => x]

def bound (xs: List Nat): List Nat := [for x in xs, let y := x + 1, if y < 5 => y]

def spread (rows: List (List Nat)): List Nat := [for row in rows => ..row]

def names (people: List Person): List Text := [for p in people, if 18 <= p.age => p.name]

def item (xs: List Nat): List Nat := [0, for x in xs => inc x, 9]

def guardedItem (n: Nat) (xs: List Nat): List Nat := [if n < 3 => n, ..xs]

def asSet (xs: List Nat): Set Nat := [for x in xs => double x].toSet

def asMap (xs: List Nat): Map Nat Nat := [for x in xs => (x, double x)].toMap

-- Clause lambdas.
def areas (shapes: List Shape): List Nat :=
  shapes.map (match
    | Circle r => 3 * r * r
    | Square side => side * side
    | Dot => 0)

def radii (shapes: List Shape): List Nat := shapes.filterMap (match some | Circle r => r)

def roundOnes (shapes: List Shape): List Shape := shapes.filter (matches | Circle _)

def total (xs: List (Nat, Nat)): Nat := xs.foldLeft 0 (match | acc, (a, b) => acc + a * b)

-- Quantifiers over a collection.
def allSmall (xs: List Nat): Bool := xs.all (x => x < 10)

theorem sameAll ∀ (xs: List Nat): ∀ (x ∈ xs) => x = x := x mem => byComputing

def someBig (xs: List Nat): Prop := ∃ (x ∈ xs) => 10 <= x

-- Method sections and pipes.
def sectionNames (people: List Person): List Text := people.map .name

def piped (xs: List Nat): List Nat := xs |> .map inc |> .filter (x => x < 10) |> .map double

def composed (xs: List Nat): Nat := xs |> .map double |> .foldLeft 0 (acc x => acc + x)

def ages (people: List Person): Nat := people |> .map .age |> .foldLeft 0 (a b => a + b)

-- A block's `let p <- e` step lowers to `Option.flatMap` with a lambda.
def sum (a b: Option Nat): Option Nat :=
  let x <- a
  let y <- b
  Some (x + y)

def lookup (people: List Person) (name: Text): Option Nat :=
  let p <- people.find (matches | { name = n, .. } if n == name)
  Some p.age

-- An `Abort` computation read as an `Option`, and with a default.
def digits (text: Text): {Abort} Nat := need text.toNat

def parsed (text: Text): Option Nat := toOption (() => digits text)

def parsedOr (text: Text): Nat := orElse 0 (() => digits text + 1)
