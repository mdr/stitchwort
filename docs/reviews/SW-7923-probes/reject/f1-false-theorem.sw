-- expect-error: E-REFL
-- A false statement about a group that was checked twice: refused, and the
-- runners agree with `byComputing` on the true ones (d2-clauses.sw).
import Std (Fail, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def evens (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k => odds k f + 1

def odds (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => evens k f + 1

theorem wrong: evens 1 seven = 1 := byComputing
