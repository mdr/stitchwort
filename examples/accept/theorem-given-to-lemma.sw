-- A theorem can't be given whole to a lemma inside its own proof
-- (`examples/reject/theorem-given-whole-to-lemma.sw`): the lemma could use
-- it at the value being proved. These are the two ways its error offers.
import Std (Eq, Nat)

-- The fact at the one value the lemma needs.
theorem ofFact ∀ (k: Nat) (fact: k + 0 = k): Succ k + 0 = Succ k := Eq.cong Succ fact

theorem addZero ∀ (n: Nat): n + 0 = n := match n with
  | Zero => byComputing
  | Succ k => ofFact k (addZero k)

-- The fact for smaller numbers only, where the lemma picks the number: here
-- it goes down by two.
theorem ofSmaller ∀ (n: Nat) (fact: ∀ (x: Nat) => x < n → x + 0 = x) (k: Nat) (small: k < n): k + 0 = k := fact k small

theorem addZeroAgain ∀ (n: Nat): n + 0 = n
    decreasing n
:=
  match n with
    | Zero => byComputing
    | Succ k => Eq.cong Succ (ofSmaller (Succ k) (x small => addZeroAgain x) k arithmetic)
