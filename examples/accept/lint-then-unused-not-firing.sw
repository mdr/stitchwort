-- Where the lint `then-unused` stays quiet: some case tried the `t`, in one
-- of the times its `cases` was checked if there were several.
import Std (Nat, Bool)

theorem oneCase ∀ (b: Bool) (n m: Nat): (if b then n + m else m + n) = m + n := cases b then arithmetic

-- The inner `cases` is checked once for each case of the outer one, and needs
-- its `then` in one of them.
theorem inner ∀ (a b: Bool) (n m: Nat) (h: a = False → n = m): (if a then 1 else n) = (if a then 1 else m) :=
  cases a then cases b then arithmetic [h byComputing]

theorem plain ∀ (b: Bool): not (not b) = b := cases

-- Tried before `b` is split, though it closes nothing there.
theorem tried ∀ (b: Bool): not (not b) = b := cases then arithmetic

@[allow "then-unused"]
theorem kept ∀ (b: Bool): not (not b) = b := cases b then arithmetic
