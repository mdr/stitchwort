import Std (List, Nat, Option)

theorem step ∀ (n: Nat) (xs: List Nat) (goal: Prop) (found: xs.contains n = True) (rest: goal): goal := rest

theorem each ∀ (goal: Prop) (rest: ∀ (k: Nat) => goal): goal := rest 0

theorem chain ∀ (n m: Nat) (xs: List Nat) (isIn: n ∈ xs) (le: n ≤ m): n ≤ m + 1 := each _ (k =>
  each _ (k =>
    each _ (k =>
      each _ (k =>
        each _ (k =>
          each _ (k =>
            step n xs _ isIn
              (step n xs _ isIn
                (step n xs _ isIn
                  (step n xs _ isIn
                    (step n xs _ isIn (step n xs _ isIn (step n xs _ isIn (step n xs _ isIn (le))))))))))))))
