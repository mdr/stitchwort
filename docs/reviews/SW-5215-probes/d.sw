import Std (Bool, List, Nat, Eq, Text, Pair)

-- A proof in the day 3 style, with the let left a proposition and each use
-- written as option B would read it.
theorem bigOnes ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne := e => e.snd > 1
  let (inList, big) := List.memFilter entries (e => overOne e) member
  let asProp: overOne entry := arithmetic
  arithmetic

theorem bigOnesBack ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries)
    (twice: entry.snd ≥ 2):
    entry ∈ entries.filter (e => e.snd > 1) :=
  let overOne := (e: (Text, Nat)) => e.snd > 1
  let holds: overOne entry := arithmetic
  List.memFilterIntro entries (e => overOne e) member holds

theorem counts ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let overOne := e => e.snd > 1
  rewrite List.lengthFilter entries (e => overOne e)
