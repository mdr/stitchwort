-- (b) An error in a member checked before the restart: reported once, with the warning beside it once.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def a (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 1
  | Succ k => c k f + 1

def b (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => "two"
  | Succ k =>
    k + 1
    match k with
      | 0 => "three"
      | Succ j => c j f + 1

def c (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => a k f + b k f
