import Std (Fail, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def capturing (n: Nat) (f: () → {Fail | e} Nat) (again: () → {Fail | e} Nat := f): {e} Nat := match n with
  | 0 => runJob (MkJob f) + runJob (MkJob again)
  | Succ k => capturing k f (again := again) + 1
