-- expect-error: E-MATCH-MOTIVE
-- A proof written in the goal whose type mentions the scrutinee: `match
-- returned: f n` would replace `f n`, but `h n` would still prove
-- `f n ≠ None`, which `Option.get` no longer wants. A variable is copied
-- with its type replaced, a proof term isn't, so `withVariable`, which takes
-- the proof as a parameter, checks (SW-6871, SW-6868).
import Std (Option, Void)

theorem withVariable ∀ (f: Nat → Option Nat) (n: Nat) (some: f n ≠ None): Some ((f n).get some) = f n :=
  match returned: f n with
    | Some _ => byComputing
    | None => Void.impossible (some returned)

theorem withTerm ∀ (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat): Some ((f n).get (h n)) = f n :=
  match returned: f n with
    | Some _ => byComputing
    | None => Void.impossible (h n returned)
