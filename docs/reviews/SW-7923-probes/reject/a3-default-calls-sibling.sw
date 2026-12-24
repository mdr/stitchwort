-- expect-error: E-MUTUAL-SIGNATURE
-- (a) A default whose value is a call of the sibling that is retyped.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat) (extra: () → {e} Nat := (() => odds 0 f)): {e} Nat := match n with
  | 0 => extra ()
  | Succ k => odds k f + 1

def odds (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => evens k f + 1

test "seven" := evens 3 seven == 10
test "seven, even" := evens 2 seven == 9

def main(): {IO} () := IO.print "${evens 3 seven} ${evens 2 seven} ${evens 0 refuse}"
