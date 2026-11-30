import Std (List)

-- Two candidate occurrences: can the first run match through the placeholder?
theorem two ∀ (xs ys: List (Nat, Nat)):
    (ys.filter (e => e.fst > 5)).length + (xs.filter (e => e.snd > 1)).length
      = ys.count (e => e.fst > 5) + xs.count (e => e.snd > 1) :=
  let big := e => (e.snd > 1: Bool)
  let step: (ys.filter (e => e.fst > 5)).length + (xs.filter (e => e.snd > 1)).length
    = (ys.filter (e => e.fst > 5)).length + xs.count (e => e.snd > 1) :=
    rewrite List.lengthFilter _ big
  rewrite step
  rewrite List.lengthFilter ys (e => e.fst > 5)
