import Std (List)

-- No tactic at all: the lemma's type compared with the statement.
theorem viaTerm ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => (e.snd > 1: Bool)
  List.lengthFilter xs big

theorem viaTermAfterUse ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => (e.snd > 1: Bool)
  let kept := xs.filter big
  List.lengthFilter xs big

theorem viaAscription ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => (e.snd > 1: Bool)
  let kept := xs.filter big
  let same: (xs.filter big).length = xs.count big := List.lengthFilter xs big
  same

theorem viaCalc ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => (e.snd > 1: Bool)
  calc (xs.filter (e => e.snd > 1)).length
    _ = xs.count big := List.lengthFilter xs big
