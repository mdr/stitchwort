import Std (List)
theorem two ∀ (xs ys: List (Nat, Nat)):
    (ys.filter (e => e.fst > 5)).length + (xs.filter (e => e.snd > 1)).length
      = (ys.filter (e => e.fst > 5)).length + xs.count (e => e.snd > 1) :=
  let big: (Nat, Nat) → Bool := e => e.snd > 1
  rewrite List.lengthFilter _ big
