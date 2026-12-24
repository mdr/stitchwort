-- (c) A function alone, retyped, with a warning in its default and one in its body.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def alone (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 1; 1)): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k =>
    k + 1
    alone k f + 1
