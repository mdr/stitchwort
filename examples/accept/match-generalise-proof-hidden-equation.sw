-- A proof written in a hypothesis's type (`first` unfolds to
-- `(f n).get (h n)`), taken out as a variable so that the `match`'s motive
-- is well-formed, and an arm that needs the unnamed `match`'s equation
-- (`h n byComputing` wants `f n = None`): the `match` is checked again with
-- the equation named, and that binding takes the proof out too
-- (docs/proposals/match-generalise-proofs.md).
-- reject/match-motive-data-hidden-equation.sw has data in the proof's place.
import Std (Option, Void)

def first (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat): Nat := (f n).get (h n)

theorem firstSome ∀ (f: Nat → Option Nat)
    (h: ∀ (k: Nat) => f k ≠ None) (n m: Nat)
    (is: first f h n = m):
    f n = Some m :=
  match f n, is with
    | Some v, is => rewrite is
    | None, _ => Void.impossible (h n byComputing)
