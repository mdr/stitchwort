-- (c) The same warnings where the restart is for defaults (SW-7969): the retyped member has one.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def evens (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 1; 1)): {e} Nat := match n with
  | 0 => start
  | Succ k =>
    k + 1
    odds k f + 1

def odds (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 2; 2)): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k =>
    k + 2
    evens k f + 1
