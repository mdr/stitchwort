-- A neighbour: the outer `rewrite` is of the goal, not `at` a fact. Here the
-- mistake inside (`same` the wrong way round) is the one reported.
import Std (List, Nat)
theorem swap ∀ (f: Nat → List Nat) (x y z: Nat) (is: f x = [y]) (same: y = z): f x = [z] :=
  rewrite is then
    let turned: z = y := same
    rewrite turned
