-- (c) A restart for a stale caller only (SW-7923): the member with the default has no row variable and is never retyped; the retyped one has no default.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def fixed (n: Nat) (bonus: Nat := (n + 1; 100)): Nat := match n with
  | 0 => bonus
  | Succ k =>
    k + 1
    left k seven + 1

def left (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k =>
    k + 2
    right k f + fixed k

def right (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k =>
    k + 3
    left k f + 1
