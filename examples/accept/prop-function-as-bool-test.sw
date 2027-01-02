-- Where a function returning `Bool` is expected, a function returning a
-- proposition with a decision procedure is decided at each argument: `big`
-- in `xs.filter big` is read as `e => big e`, and `big e`, a proposition,
-- is decided as it would be written there (D3816; Lean's
-- `Decidable.predToBool`). The name stays a proposition, so it also serves
-- as a predicate.

import Std (List, Text)

-- A `let` whose parameter's type only the use says.
def bigOnes (entries: List (Text, Nat)): List (Text, Nat) :=
  let big := e => e.snd > 1
  entries.filter big

def bigCount (entries: List (Text, Nat)): Nat :=
  let big := e => e.snd > 1
  entries.count big

def below (limit: Nat) (xs: List Nat): List Nat :=
  let small := (x: Nat) => x < limit
  xs.takeWhile small

-- A definition that is a proposition.
def isSmall (n: Nat): Prop := n < 3

def smalls (xs: List Nat): List Nat := xs.filter isSmall

-- Membership, not a comparison.
def seenOnes (seen xs: List Nat): List Nat :=
  let known := x => x ∈ seen
  xs.filter known

-- Two arguments.
def descending (xs: List Nat): List Nat :=
  let later := (a b: Nat) => a ≥ b
  xs.sortWith later

-- The same term as the function written out: the two hashes agree.
def descendingByHand (xs: List Nat): List Nat :=
  let later := (a b: Nat) => a ≥ b
  xs.sortWith (a b => later a b)

test "bigOnes" := bigOnes [("a", 1), ("b", 2)] == [("b", 2)]
test "bigCount" := bigCount [("a", 1), ("b", 2), ("c", 5)] == 2
test "below" := below 3 [1, 2, 5, 1] == [1, 2]
test "smalls" := smalls [1, 5, 2] == [1, 2]
test "seenOnes" := seenOnes [1, 2] [2, 3] == [2]
test "descending" := descending [1, 3, 2] == [3, 2, 1]
test "descendingByHand" := descendingByHand [1, 3, 2] == [3, 2, 1]

-- A lemma stated with the function written inline rewrites the named one:
-- `big` is decided as `e.snd > 1` written in the lambda is (`Nat.leq`).
theorem counts ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let big := e => e.snd > 1
  rewrite List.lengthFilter entries big

-- An earlier use on its own fixes the parameter's type.
theorem countsAfterUse ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let big := e => e.snd > 1
  let kept := entries.filter big
  rewrite List.lengthFilter entries big

theorem bigOnesAreBig ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let big := e => e.snd > 1
  let (inList, isBig) := List.memFilterElim entries big member
  arithmetic

theorem bigOnesKept ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries)
    (twice: entry.snd ≥ 2):
    entry ∈ entries.filter (e => e.snd > 1) :=
  let big := e => e.snd > 1
  List.memFilterIntro entries big member arithmetic

-- One name as a test and as a predicate.
theorem smallKept ∀ (xs: List Nat) (x: Nat) (member: x ∈ xs) (small: isSmall x): x ∈ xs.filter isSmall :=
  List.memFilterIntro xs isSmall member small
