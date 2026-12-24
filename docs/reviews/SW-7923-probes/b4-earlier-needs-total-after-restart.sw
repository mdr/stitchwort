-- (b) The earlier member checks at first, and after the restart needs its own row total (it calls the retyped one): retyped in turn, without a second restart.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat) (g: () → {e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k => odds k f g + Fail.orElse 0 (() => (g (); Fail.fail "x"))

def odds (n: Nat) (f: () → {Fail | e} Nat) (g: () → {e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => evens k f g + 1

def main(): {IO} () := IO.print "${evens 3 seven (() => 5)} ${evens 2 refuse (() => 5)}"
