-- expect-error: E-REWRITE-TARGET
-- `then` gives a name a new type for the rest of the proof, so it needs a local
-- name after `at`. Without `then`, any term can be rewritten where it stands.
theorem bad ∀ (n m: Nat) (e: n = m) (k: Nat): m + Succ k = Succ (m + k) :=
  rewrite e at Nat.addSucc n k then Nat.addSucc m k
