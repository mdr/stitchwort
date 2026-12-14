-- A proof written in the goal whose expected type mentions what a `rewrite`
-- replaces: `rewrite e` with `e: f n = Some m` replaces `f n` by the motive's
-- variable `x`, where `h n` would still prove `f n ≠ None` and `Option.get`
-- wants `x ≠ None`. The proof is carried along the rule to the type its
-- place then expects, as `match` takes it out as a variable
-- (docs/proposals/match-generalise-proofs.md §7). Under the goal's `∀`s
-- (`underForall`) the proof mentions `k` and is carried where it is; right
-- to left (`rightToLeft`) and in a hypothesis (`inHypothesis`) too.
-- reject/rewrite-motive-data-term.sw has data in such a place.
import Std (Option)

theorem withTerm ∀ (f: Nat → Option Nat)
    (h: ∀ (k: Nat) => f k ≠ None) (n m: Nat)
    (e: f n = Some m):
    Some ((f n).get (h n)) = f n :=
  rewrite e

def at (f: Nat → Option Nat) (k n: Nat) (some: f n ≠ None): Nat := (f n).get some + k

theorem underForall ∀ (f: Nat → Option Nat)
    (h: ∀ (k n: Nat) => f n ≠ None) (n m: Nat)
    (e: f n = Some m):
    ∀ (k: Nat) => at f k n (h k n) = m + k :=
  rewrite e then _ => byComputing

theorem rightToLeft ∀ (f: Nat → Option Nat)
    (h: ∀ (k: Nat) => f k ≠ None) (n m: Nat)
    (e: Some m = f n):
    Some ((f n).get (h n)) = f n :=
  rewrite <- e

theorem inHypothesis ∀ (f: Nat → Option Nat)
    (h: ∀ (k: Nat) => f k ≠ None) (n m: Nat)
    (e: f n = Some m)
    (big: (f n).get (h n) > 3):
    m > 3 :=
  rewrite e at big then big
