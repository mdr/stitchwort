-- (c) Warnings in a default's value and in bodies; no member is retyped. The count to compare the others with.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def evens (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 1; 1)): {Fail | e} Nat := match n with
  | 0 => f () + start
  | Succ k =>
    k + 1
    odds k f + 1

def odds (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 2; 2)): {Fail | e} Nat := match n with
  | 0 => start
  | Succ k =>
    k + 2
    evens k f + 1
