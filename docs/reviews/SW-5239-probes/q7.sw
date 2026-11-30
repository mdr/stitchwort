import Std (List)

-- `rewrite repeatedly` takes "this rule fits nowhere" as normal: does the
-- rule that uses the let get settled?
theorem rep ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := e => e.snd > 1
  rewrite repeatedly [List.lengthFilter xs (e => big e)]

theorem repAnnotated ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length = xs.count (e => e.snd > 1) :=
  let big := (e: (Nat, Nat)) => e.snd > 1
  rewrite repeatedly [List.lengthFilter xs (e => big e)]

-- Two rules in one rewrite; the second uses the let.
theorem twoRules ∀ (xs: List (Nat, Nat)): (xs.filter (e => e.snd > 1)).length + 0 = xs.count (e => e.snd > 1) :=
  let big := e => e.snd > 1
  rewrite Nat.addZero _, List.lengthFilter xs (e => big e)
