import Std (Bool, List, Nat, Eq, Text, Pair)

-- result Bool, parameter type from the first use, which stands alone (as in day 3)
theorem resultOnlyAlone ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne := e => (e.snd > 1: Bool)
  let kept := entries.filter overOne
  let (inList, big) := List.memFilter entries overOne member
  arithmetic

theorem resultOnlyAloneRewrite ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let overOne := e => (e.snd > 1: Bool)
  let kept := entries.filter overOne
  rewrite List.lengthFilter entries overOne

-- B's reading with the parameter's type written
theorem etaTyped ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne := (e: (Text, Nat)) => e.snd > 1
  let (inList, big) := List.memFilter entries (e => overOne e) member
  arithmetic

theorem etaTypedRewrite ∀ (entries: List (Text, Nat)):
    (entries.filter (e => e.snd > 1)).length = entries.count (e => e.snd > 1) :=
  let overOne := (e: (Text, Nat)) => e.snd > 1
  rewrite List.lengthFilter entries (e => overOne e)
