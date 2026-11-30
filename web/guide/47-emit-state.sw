import Std (Emit, List, Nat, Random, State, Text)

-- `Emit` reports an item and carries on; a handler outside decides what
-- becomes of the items. `Emit.toList` collects them, with the result.
def total (xs: List Nat): {Emit Text} Nat :=
  xs.forEach (x => Emit.emit "saw ${x}")
  xs.sum

test "items and result" := Emit.toList (() => total [1, 2, 4]) == (["saw 1", "saw 2", "saw 4"], 7)

-- `Emit.fold` combines the items as they come, so nothing is stored.
def evens: Nat → {Emit Nat} ()
  | Zero => Emit.emit 0
  | Succ n =>
    evens n
    if (Succ n) % 2 == 0 then Emit.emit (Succ n) else ()

test "a sum of the items" := (Emit.fold 0 (+) (() => evens 8)).fst == 20

-- `State` is a value that changes as the computation runs: `State.get`,
-- `State.put` and `State.modify`. `State.run` starts it from a value and
-- gives back the final state and the result; `eval` keeps the result, `exec`
-- the state.
def tick (): {State Nat} () := State.modify (n => n + 1)

def twice (): {State Nat} Nat :=
  tick ()
  tick ()
  State.get ()

test "ticks" := State.run 5 twice == (7, 7)
test "only the state" := State.exec 0 twice == 2

-- A callback that changes state works anywhere a function does, even `map`.
def numbered (names: List Text): {State Nat} List Text :=
  names.map (name => "${State.update (n => (n, n + 1))}. ${name}")

test "numbered" := State.eval 1 (() => numbered ["tea", "milk"]) == ["1. tea", "2. milk"]

-- Random numbers are drawn over `State`: the seed is the state. The same seed
-- gives the same draws, so a test can replay them.
def roll (): {State Nat} Nat := Random.drawBetween 1 6

test "a die" := Random.eval 2026 roll in 1 ..= 6
test "replayed" := Random.eval 2026 roll == Random.eval 2026 roll
