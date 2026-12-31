-- A `decreasing` function's own calls may leave out a parameter that has a
-- default, as any other call may: the default is then used again, not the
-- value this call was given. And one whose body needs its row variable total
-- (it hands a computation in `{e}` to a pure helper) is checked with it total,
-- with defaults and without, as a function that ends by its patterns is.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

def stepsDown (n: Nat) (step: Nat := 1): Nat
    decreasing n
:=
  if small: n < 5 then step else stepsDown (n - 5) + step

test "left out" := stepsDown 12 == 3
test "given to the first call only" := stepsDown 12 (step := 10) == 12

-- A default that uses the parameters before it, of the call it is left out of.
def fives (n: Nat) (base: Nat := n + 1) (count: Nat := base * 2): Nat
    decreasing n
:=
  if small: n < 5 then base + count else fives (n - 5) (count := count + 1)

test "from the earlier parameters" := fives 7 == 20
test "one given" := fives 7 (base := 1) == 6

-- The proof of the decrease is still given by name.
def proved (n: Nat) (step: Nat := 1): Nat
    decreasing n
:=
  if big: 9 < n then proved (n / 10) [decreasing := Nat.divTenLess n big] + step else step

test "with the proof given" := proved 1234 == 4

-- The same calls written with a dot.
type Queue = { waiting: Nat }

def Queue.served (queue: Queue): Queue := { waiting = queue.waiting - 5 }

def Queue.rounds (queue: Queue) (each: Nat := 1) (last: Nat := each * 10): Nat
    decreasing queue.waiting
:=
  if small: queue.waiting < 5 then last
  else if big: 20 < queue.waiting then queue.served.rounds (last := last) [decreasing := arithmetic] + each
  else queue.served.rounds + each

test "with a dot" := { waiting = 12 }.rounds (each := 2) == 13
test "with a dot and the proof" := { waiting = 22 }.rounds (each := 2) (last := 3) == 15

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def total (n: Nat) (f: () → {Fail | e} Nat) (start: Nat): {e} Nat
    decreasing n
:=
  if small: n < 5 then runJob (MkJob f) + start else total (n - 5) f start + 1

test "a total row" := total 12 seven 2 == 11

def totalFrom (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2) (other: () → {Fail | e} Nat := f): {e} Nat
    decreasing n
:=
  if small: n < 5 then runJob (MkJob f) + runJob (MkJob other) + start else totalFrom (n - 5) f (start := start) + 1

test "a total row, defaults left out" := totalFrom 12 seven == 18
test "a total row, one given" := totalFrom 12 refuse (start := 4) == 6

def main(): {IO} () := IO.print "${stepsDown 12} ${fives 7} ${proved 1234} ${total 12 seven 2} ${totalFrom 12 seven}"
