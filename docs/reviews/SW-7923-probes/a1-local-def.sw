-- (a) A local definition of the earlier member calls the sibling that is retyped.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat): {e} Nat :=
  def viaOdds (k: Nat): {e} Nat := odds k f
  match n with
    | 0 => 0
    | Succ k => viaOdds k + 1

def odds (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => evens k f + 1

test "seven" := evens 3 seven == 10
test "refuse" := evens 3 refuse == 3

def main(): {IO} () := IO.print "${evens 3 seven} ${evens 3 refuse} ${odds 4 seven}"
