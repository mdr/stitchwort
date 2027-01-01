-- expect-error: E-MATCH-MOTIVE
-- One scrutinee mentions another, and so does the goal. Where it doesn't, they
-- are matched as two values (accept/match-overlapping.sw).
import Std (Nat)

theorem overlap ∀ (f: Nat → Nat) (n: Nat): f n + 0 = f n := match f n, f (f n) with | _, _ => byComputing
