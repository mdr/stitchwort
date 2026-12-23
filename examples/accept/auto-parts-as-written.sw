-- `auto` on a goal whose part a procedure decides only as written:
-- `Nat.pow 2 (Succ k)` computes one step, to `Nat.pow 2 k * 2`, so the
-- decision of the conjunction as computed is stuck on its first part. Retried
-- as written, `Decidable.andThen` fits, and its first part is matched as
-- written too, where `Nat.decPowSuccNotZero` decides it.
import Std (Nat)

def bothNonzero (n k: Nat) [auto ok: Nat.pow 2 (Succ k) ≠ 0 ∧ 1 < 2]: Nat := n / Nat.pow 2 (Succ k)

def useBoth (n k: Nat): Nat := bothNonzero n k

def eitherNonzero (k: Nat) [auto ok: 2 < 1 ∨ Nat.pow 3 (Succ k) ≠ 0]: Nat := k

def useEither (k: Nat): Nat := eitherNonzero k

def nested (k: Nat) [auto ok: (2 < 1 ∨ Nat.pow 2 (Succ k) ≠ 0) ∧ ¬(Nat.pow 3 (Succ k) = 0)]: Nat := k

def useNested (k: Nat): Nat := nested k

test "useBoth" := useBoth 64 1 == 16
