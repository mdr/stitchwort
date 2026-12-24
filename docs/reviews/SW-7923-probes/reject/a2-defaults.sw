-- expect-error: E-TYPE-MISMATCH
-- Finding 1: this should check, and doesn't (the default is lost when the function is retyped total).
-- (a) Both members have a parameter default; the later one is retyped.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 1): {e} Nat := match n with
  | 0 => start
  | Succ k => odds k f (start := start) + 1

def odds (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => evens k f + 1

test "seven" := evens 3 seven == 12
test "refuse" := evens 3 refuse (start := 4) == 7

def main(): {IO} () := IO.print "${evens 3 seven} ${evens 3 refuse (start := 4)} ${odds 4 seven}"
