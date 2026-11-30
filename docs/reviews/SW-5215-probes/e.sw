import Std (Bool, List, Nat, Eq, Text, Pair)

-- result written as Bool, parameter type left to the use: first use inside a lemma call
theorem resultOnly ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne := e => (e.snd > 1: Bool)
  let (inList, big) := List.memFilter entries overOne member
  arithmetic

theorem resultOnlyRewrite ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let overOne := e => (e.snd > 1: Bool)
  rewrite List.lengthFilter entries overOne

-- option B's reading, first use on its own as in day 3 (`let entries := … .filter overOne`)
theorem etaFirstAlone ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne := e => e.snd > 1
  let kept := entries.filter (e => overOne e)
  let (inList, big) := List.memFilter entries (e => overOne e) member
  arithmetic

theorem etaFirstAloneRewrite ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let overOne := e => e.snd > 1
  let kept := entries.filter (e => overOne e)
  rewrite List.lengthFilter entries (e => overOne e)

-- fully annotated, as today
theorem full ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne: (Text, Nat) → Bool := e => e.snd > 1
  let (inList, big) := List.memFilter entries overOne member
  arithmetic

theorem fullRewrite ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let overOne: (Text, Nat) → Bool := e => e.snd > 1
  rewrite List.lengthFilter entries overOne
