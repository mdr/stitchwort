-- (d) Members defined by clauses, and a theorem about them after the group.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens: (n: Nat) → (f: () → {Fail | e} Nat) → {e} Nat
  | 0, _ => 0
  | Succ k, f => odds k f + 1

def odds: (n: Nat) → (f: () → {Fail | e} Nat) → {e} Nat
  | 0, f => runJob (MkJob f)
  | Succ k, f => evens k f + 1

theorem evensZero ∀ (f: () → {Fail} Nat): evens 0 f = 0 := byComputing

theorem evensOne: evens 1 seven = 8 := byComputing

theorem evensOneRefused: evens 1 refuse = 1 := byComputing

test "seven" := evens 3 seven == 10

def main(): {IO} () := IO.print "${evens 3 seven} ${evens 3 refuse} ${odds 4 seven}"
