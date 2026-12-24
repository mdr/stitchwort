-- expect-error: E-TYPE-MISMATCH
-- (a) A `decreasing` function that needs its row total, with and without a default.
import Std (Fail, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def noDefault (n: Nat) (f: () → {Fail | e} Nat): {e} Nat
    decreasing n
:=
  if h: n == 0 then runJob (MkJob f) else noDefault (n - 1) f + 1

def needy (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat
    decreasing n
:=
  if h: n == 0 then runJob (MkJob f) + start else needy (n - 1) f (start := start) + 1
