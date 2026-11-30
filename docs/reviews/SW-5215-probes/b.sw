import Std (Bool, List, Nat, Eq, Text)

-- the day 3 shape, with the eta that option B would insert
def overOnes (entries: List (Text, Nat)): List (Text, Nat) :=
  let overOne := entry => entry.snd > 1
  entries.filter (entry => overOne entry)

def counted (entries: List (Text, Nat)): Nat :=
  let overOne := entry => entry.snd > 1
  entries.count (entry => overOne entry)

-- two arguments
def rises (xs ys: List Nat): List Bool :=
  let less := (a b: Nat) => a < b
  xs.zipWith ys (a b => less a b)

-- a definition that is a proposition
def isSmall (n: Nat): Prop := n < 3

def smalls (xs: List Nat): List Nat := xs.filter (n => isSmall n)

-- membership, which is not an order comparison
def seenOnes (seen xs: List Nat): List Nat :=
  let known := x => x ∈ seen
  xs.filter (x => known x)

test "overOnes" := overOnes [("a", 1), ("b", 2)] == [("b", 2)]
test "counted" := counted [("a", 1), ("b", 2), ("c", 5)] == 2
test "rises" := rises [1, 5] [2, 3] == [True, False]
test "smalls" := smalls [1, 5, 2] == [1, 2]
test "seenOnes" := seenOnes [1, 2] [2, 3] == [2]
