-- (a) The earlier member's calls are inside a let-bound match and a lambda.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k =>
    let step: Nat → {e} Nat := match
      | 0 => odds k f
      | Succ _ => 3
    let later := () => odds k f
    step 0 + later ()

def odds (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => evens k f + 1

test "seven" := evens 3 seven == 30

def main(): {IO} () := IO.print "${evens 3 seven} ${evens 3 refuse} ${odds 4 seven}"
