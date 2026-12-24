-- expect-error: E-TYPE-MISMATCH
-- Finding 1: this should check, and doesn't (the default is lost when the function is retyped total).
-- (a) One function alone with a parameter default, retyped total: is its default kept? (Not a group: the baseline's behaviour.)
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def alone (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => alone k f + 1

test "seven" := alone 3 seven == 12

def main(): {IO} () := IO.print "${alone 3 seven} ${alone 3 refuse (start := 4)}"
