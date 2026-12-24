-- (b) A warning in the earlier member's body, which is checked twice: reported once?
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k =>
    k + 1
    odds k f + 1

def odds (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k =>
    k + 2
    evens k f + 1

def main(): {IO} () := IO.print "${evens 3 seven}"
