-- (d) A theorem in the group: the later member cites it, and it is about the earlier one.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k =>
    let same := sameNumber k
    odds k f + 1

theorem sameNumber ∀ (n: Nat): n = n :=
  let job := odds n seven
  byComputing

def odds (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => evens k f + 1

test "seven" := evens 3 seven == 10

def main(): {IO} () := IO.print "${evens 3 seven} ${evens 3 refuse} ${odds 4 seven}"
