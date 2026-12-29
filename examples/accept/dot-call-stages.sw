-- A method that performs before it returns a function, called by a dot with
-- the arguments of both: it is run, and its result given the rest, as called
-- by its name. So is one that a value is piped into. A default is given by
-- name in a call that a variable is piped into, as where a literal is
-- (SW-9120).
import Std (Fail, Nat)

type Box = { note: Nat }

def Box.plain (box: Box) (by: Nat): {Fail} (Nat → Nat) :=
  if box.note == 0 then Fail.fail "empty" else n => n * 100 + by * 10 + box.note
def Box.both (box: Box) (by: Nat) (plus: Nat := 1): {Fail} (Nat → {Fail} Nat) :=
  if box.note == 0 then Fail.fail "empty" else n => if n == 0 then Fail.fail "zero" else n * 100 + by * 10 + plus

def byName (box: Box): {Fail} Nat := Box.plain box 3 4
def byDot (box: Box): {Fail} Nat := box.plain 3 4
def inSum (box: Box): {Fail} Nat := 1 + box.plain 3 4
def piped (box: Box) (n: Nat): {Fail} Nat := n |> (box.plain 3)
def pipedLiteral (box: Box): {Fail} Nat := 4 |> box.plain 3
def bothStages (box: Box) (n: Nat): {Fail} Nat := box.both 3 n (plus := 2)
def argumentRuns (box: Box): {Fail} Nat := box.plain (box.plain 0 0) 4

test "stages" :=
  Fail.orElse [] (() =>
    [
      byName { note = 9 },
      byDot { note = 9 },
      inSum { note = 9 },
      piped { note = 9 } 4,
      pipedLiteral { note = 9 },
      bothStages { note = 9 } 4,
      argumentRuns { note = 9 }
    ])
    == [439, 439, 440, 349, 349, 432, 499]
test "the first stage fails" := Fail.orElse 7 (() => byDot { note = 0 }) == 7
test "the second stage fails" := Fail.orElse 7 (() => bothStages { note = 9 } 0) == 7

def Box.scaled (box: Box) (by: Nat) (plus: Nat := 1): Nat → Nat := n => n * 100 + by * 10 + plus + box.note

def named (box: Box) (n: Nat): Nat := n |> box.scaled 3 (plus := 2)
def namedLiteral (box: Box): Nat := 4 |> (box.scaled 3 (plus := 2))
def leftOut (box: Box) (n: Nat): Nat → Nat := n |> box.scaled

test "a default by name" := named { note = 5 } 4 == 347
test "a default by name, a literal piped" := namedLiteral { note = 5 } == 347
test "a default left out" := leftOut { note = 5 } 4 3 == 346

theorem namedIs ∀ (box: Box) (n: Nat): named box n = Box.scaled box n 3 (plus := 2) := byComputing
