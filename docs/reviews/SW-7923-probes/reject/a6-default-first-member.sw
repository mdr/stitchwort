-- expect-error: E-TYPE-MISMATCH
-- Finding 1: this should check, and doesn't (the default is lost when the function is retyped total).
-- (a) A group whose first member has a default and needs the total row itself (no restart on either binary).
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def odds (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => evens k f + 1

def evens (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 1
  | Succ k => odds k f + 1

test "seven" := odds 3 seven == 12

def main(): {IO} () := IO.print "${odds 3 seven} ${odds 3 refuse (start := 4)}"
