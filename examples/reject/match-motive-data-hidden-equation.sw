-- expect-error: E-MATCH-MOTIVE
-- accept/match-generalise-proof-hidden-equation.sw with data in the
-- proof's place: `first` unfolds to `label (f n) (t n)`, and `t n`, a
-- `Tag (f n)`, would have to be a `Tag x` once `f n` is `x`. Data is never
-- taken out as a variable, on the first binding or on the retry with the
-- equation named, since what the arms prove would no longer be about it.
import Std (Option, Void)

type Tag: Option Nat → Type = | MkTag (o: Option Nat) (n: Nat): Tag o

def label (o: Option Nat) (t: Tag o): Nat := match t with | MkTag _ n => n

def first (f: Nat → Option Nat) (t: ∀ (k: Nat) => Tag (f k)) (n: Nat): Nat := label (f n) (t n)

theorem firstSome ∀ (f: Nat → Option Nat)
    (h: ∀ (k: Nat) => f k ≠ None)
    (t: ∀ (k: Nat) => Tag (f k)) (n m: Nat)
    (is: first f t n = m):
    f n = Some m :=
  match f n, is with
    | Some v, is => rewrite is
    | None, _ => Void.impossible (h n byComputing)
