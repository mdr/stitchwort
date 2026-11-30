namespace Probe.Uses
import Std (Set, Fail)
import Probe.St (State, tick)

-- Day 21's dedupe, by hand.
def dedupeByHand (reached: List Nat) (seen: Set Nat): (List Nat, Set Nat) :=
  let (kept, seenNow) := reached.foldLeft ([], seen) (((kept, seenSoFar)) n =>
    if n ∈ seenSoFar then (kept, seenSoFar) else ([n, ..kept], seenSoFar.insert n))
  (kept.reverse, seenNow)

-- The same with State: the set is the state, the filter reads as a filter.
def firstSight (n: Nat): {State (Set Nat)} Bool :=
  if n ∈ State.get() then False
  else
    State.modify (.insert n)
    True

def dedupe (reached: List Nat) (seen: Set Nat): (List Nat, Set Nat) := State.run seen (() => reached.filter firstSight)

test "dedupe agrees" := dedupe [3, 1, 3, 2, 1] [2].toSet == dedupeByHand [3, 1, 3, 2, 1] [2].toSet
test "dedupe" := (dedupe [3, 1, 3, 2, 1] [2].toSet).fst == [3, 1]

-- Numbering lines: a counter inside a map.
def numbered (lines: List Text): List Text := State.eval 1 (() => lines.map (line => "${tick()}: ${line}"))

test "numbered" := numbered ["a", "b"] == ["1: a", "2: b"]

-- Parsing with a counter and failure together.
def countedNats (words: List Text): {Fail} (List Nat, Nat) := State.run 0 (() =>
  words.map (w =>
    State.modify (n => n + 1)
    w.toNatOrFail))

test "counted" := Fail.toResult (() => countedNats ["1", "2"]) == Ok ([1, 2], 2)
