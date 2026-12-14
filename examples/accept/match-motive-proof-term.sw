-- A proof written in the goal whose expected type mentions the scrutinee:
-- `match returned: f n` replaces `f n` by a variable `x`, where `h n` would
-- still prove `f n ≠ None` and `Option.get` wants `x ≠ None`. The proof is
-- taken out as a variable of that type, which the arms see refined
-- (docs/proposals/match-generalise-proofs.md), as a proof given as a
-- parameter (`withVariable`) is copied. Proofs in a hypothesis's type
-- (`withHypothesis`) and under the goal's `∀`s (`underForall`, closed over
-- `k`) are taken out too. reject/match-motive-data-term.sw has data in
-- such a place.
import Std (Option, Void)

theorem withVariable ∀ (f: Nat → Option Nat) (n: Nat) (some: f n ≠ None): Some ((f n).get some) = f n :=
  match returned: f n with
    | Some _ => byComputing
    | None => Void.impossible (some returned)

theorem withTerm ∀ (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat): Some ((f n).get (h n)) = f n :=
  match returned: f n with
    | Some _ => byComputing
    | None => Void.impossible (h n returned)

def withHypothesis (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat) (big: (f n).get (h n) > 3): Nat :=
  match f n with
    | Some v => v
    | None => 0

def at (f: Nat → Option Nat) (k n: Nat) (some: f n ≠ None): Nat := (f n).get some + k

theorem underForall ∀ (f: Nat → Option Nat)
    (h: ∀ (k n: Nat) => f n ≠ None) (n: Nat):
    ∀ (k: Nat) => at f k n (h k n) = at f k n (h k n) :=
  match returned: f n with
    | Some _ => _ => byComputing
    | None => Void.impossible (h 0 n returned)
