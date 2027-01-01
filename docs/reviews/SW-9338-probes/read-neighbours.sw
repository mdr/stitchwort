-- Which test facts are read down to a function by one `.read`.
theorem one ∀ (a b: Nat) (same: a = b) (fact: (a == b) = False): Void := fact.read same
theorem two ∀ (a b: Nat) (same: a = b) (fact: (a != b) = True): Void := fact.read same
theorem three ∀ (a b: Nat) (apart: a ≠ b) (fact: (a != b) = False): Void := apart fact.read
theorem four ∀ (a b: Nat) (same: a = b) (fact: ¬((a != b) = False)): Void := fact.read same
theorem five ∀ (a b: Nat) (same: a = b) (fact: ¬((a == b) = True)): Void := fact.read same
