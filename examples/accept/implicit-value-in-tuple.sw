-- A name that takes implicit arguments, used as a value inside a tuple,
-- a record or a list with no expected type, gets them as unknowns, worked
-- out later: here the fold's seed learns `Set Nat` from `visit`, the
-- argument after it (SW-6588; the tuple once kept `Set.empty`'s
-- `[k: Type] [auto ord: Ord k]` unapplied).
import Std (List, Nat, Set)

def visit (checked: (Set Nat, List Nat)) (n: Nat): (Set Nat, List Nat) :=
  let (seen, found) := checked
  (seen.insert n, [n, ..found])

def run (xs: List Nat): List Nat := xs.foldLeft (Set.empty, []) visit |> Pair.snd

test "a tuple seeded with Set.empty" := run [3, 1, 3, 2] == [2, 3, 1, 3]

def swapped (checked: (List Nat, Set Nat)) (n: Nat): (List Nat, Set Nat) :=
  let (found, seen) := checked
  ([n, ..found], seen.insert n)

def runSwapped (xs: List Nat): Nat := (xs.foldLeft ([], Set.empty) swapped |> Pair.snd).size

test "Set.empty second in the tuple" := runSwapped [3, 1, 3, 2] == 3

type Acc = { seen: Set Nat, count: Nat }

def step (acc: Acc) (n: Nat): Acc := { seen = acc.seen.insert n, count = acc.count + 1 }

def runRecord (xs: List Nat): Nat := (xs.foldLeft { seen = Set.empty, count = 0 } step).count

test "a record seeded with Set.empty" := runRecord [3, 1, 3] == 3

def addTo (sets: List (Set Nat)) (n: Nat): List (Set Nat) := sets.map (.insert n)

def runList (xs: List Nat): Nat := (xs.foldLeft [Set.empty] addTo).length

test "a list seeded with Set.empty" := runList [3, 1, 3] == 1
