-- expect-error: E-TYPE-MISMATCH
-- A function left as `_` is worked out from a later argument's type where
-- that type applies it to variables. Applied to `key + 1`, against a call
-- that doesn't end with the same arguments, there is no one function to
-- read off (`a b => under b a`, `a b => under (key + 1) a`, and more), so it
-- has to be written (SW-5770).

def under (a b: Nat): Nat := a - b

theorem underAtMost ∀ (a b: Nat): under a b ≤ a := arithmetic []

theorem atKey ∀ (key: Nat) (cost: Nat → Nat → Nat) (bound: Nat)
    (cheap: ∀ (other: Nat) => cost other key ≤ bound):
    cost 0 key ≤ bound :=
  cheap 0

theorem underNext ∀ (key: Nat): under (key + 1) 0 ≤ key + 1 :=
  atKey (key + 1) _ (key + 1) (other => underAtMost (key + 1) other)
