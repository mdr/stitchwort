-- A `let`-bound lambda whose parameter's type only a later use says:
-- `e.snd` waits for it, and so does the dictionary of the `>` on it. Used
-- where a `Bool` is expected, the comparison is decided as the same `>`
-- written with its types known is (`2 <= e.snd`), not through the
-- dictionary while it was still unknown (SW-5238), so proofs about the
-- `let` meet the statement's terms.

import Std (List)

-- Decided, and computed as the comparison written out.
theorem decidedAlike ∀ (x: (Nat, Nat)): (x.snd > 1: Bool) = (x.snd > 1: Bool) :=
  let big := e => e.snd > 1
  let same: (big x: Bool) = (x.snd > 1: Bool) := byComputing
  same

-- A fact about the decision, as the statement writes it.
def bigAt (x: (Nat, Nat)) (holds: (x.snd > 1: Bool) = True): Nat :=
  let big := e => e.snd > 1
  let decided: (big x: Bool) = True := holds
  x.snd

-- A filter by the `let`, as a lemma's argument, against a fact about the
-- filter written out.
theorem keptIsBig ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne := e => e.snd > 1
  let (inList, big) := List.memFilterElim entries (e => overOne e) member
  arithmetic

-- The same after a use on its own has fixed the parameter's type.
theorem keptIsBigAfterUse ∀ (entries: List (Text, Nat)) (entry: (Text, Nat))
    (member: entry ∈ entries.filter (e => e.snd > 1)):
    entry.snd ≥ 2 :=
  let overOne := e => e.snd > 1
  let kept := entries.filter (e => overOne e)
  let (inList, big) := List.memFilterElim entries (e => overOne e) member
  arithmetic

test "bigAt" := bigAt (1, 5) byComputing == 5
