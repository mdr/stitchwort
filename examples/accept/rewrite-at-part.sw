-- A part of a hypothesis is rewritten by naming the result, as the note of
-- `rewrite … at h.right then …` says (examples/reject/rewrite-at-part.sw).
import Std (Nat)

theorem swapped ∀ (a b c: Nat) (e: a = b) (h: c = 0 ∧ a = 3): b = 3 ∧ c = 0 :=
  let right := rewrite e at h.right
  (right, h.left)

theorem backwards ∀ (a b c: Nat) (e: b = a) (h: c = 0 ∧ a = 3): b = 3 ∧ c = 0 :=
  let right := rewrite <- e at h.right
  (right, h.left)

theorem repeated ∀ (a b c: Nat) (e: a = b) (h: c = 0 ∧ a = 3): b = 3 ∧ c = 0 :=
  let right := rewrite repeatedly [e] at h.right
  (right, h.left)

-- Of a lemma applied to its arguments.
theorem ofACall ∀ (n m: Nat) (e: n = m) (k: Nat): m + Succ k = Succ (m + k) :=
  let fact := rewrite e at Nat.addSucc n k
  fact
