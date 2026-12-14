-- expect-error: E-REFL
-- The `0` arm needs the unnamed `match`'s equation (`h n byComputing`
-- wants `weight (f n) = 5`, which holds once `f n` is `0`), and the `Succ`
-- arm is wrong (`v` need not be `0`). Checked again with the equation,
-- the `0` arm checks and the `Succ` arm fails, so the `0` arm's error says
-- that naming the equation takes it away. match-refl-false-premise.sw,
-- where the equation doesn't help, has no such note.
import Std (Void)

def weight (n: Nat): Nat := match n with | 0 => 5 | Succ _ => 1

theorem atZero ∀ (f: Nat → Nat) (h: ∀ (k: Nat) => weight (f k) ≠ 5) (n: Nat):
    f n = 1 :=
  match f n with
    | 0 => Void.impossible (h n byComputing)
    | Succ v => byComputing
