-- expect-error: E-TERMINATION
-- A theorem given whole to a lemma inside its own proof (SW-4059). It must
-- be refused: `next` uses what it is given at the very number being proved,
-- so `never` would prove a false statement. `applyEq` doesn't, but its type
-- doesn't say so. The error says what to write instead
-- (`examples/accept/theorem-given-to-lemma.sw`).
import Std (Eq, Nat)

def applyEq (f: ∀ (n: Nat) => n = n) (k: Nat): k = k := f k

theorem recEq ∀ (n: Nat): n = n := match n with
  | Zero => byComputing
  | Succ k => Eq.cong Succ (applyEq (x => recEq x) k)

theorem next ∀ (f: ∀ (n: Nat) => n = n + 1) (k: Nat): Succ k = Succ k + 1 := f (Succ k)

theorem never ∀ (n: Nat): n = n + 1 := match n with
  | Zero => never 0
  | Succ k => next never k
