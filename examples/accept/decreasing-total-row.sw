-- A `decreasing` function whose body needs its row variable total (it hands a
-- computation in `{e}` to a pure helper) is checked with it total, with
-- defaults and without, as a function that ends by its patterns is.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def total (n: Nat) (f: () → {Fail | e} Nat) (start: Nat): {e} Nat
    decreasing n
:=
  if small: n < 5 then runJob (MkJob f) + start else total (n - 5) f start + 1

test "a total row" := total 12 seven 2 == 11

-- The defaults are made again at the total row.
def totalFrom (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2) (other: () → {Fail | e} Nat := f): {e} Nat
    decreasing n
:=
  if small: n < 5 then runJob (MkJob f) + runJob (MkJob other) + start
  else totalFrom (n - 5) f (start := start) (other := other) + 1

test "defaults left out" := totalFrom 12 seven == 18
test "one given" := totalFrom 12 refuse (start := 4) == 6

def main(): {IO} () := IO.print "${total 12 seven 2} ${totalFrom 12 seven}"
