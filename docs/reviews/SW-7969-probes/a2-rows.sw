-- (a, b) Defaults with the row variable in their types, capturing a parameter whose type has it (shape i), and two row variables.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def withCallback (n: Nat) (f: () → {Fail | e} Nat) (extra: () → {e} Nat := (() => 1)): {e} Nat := match n with
  | 0 => runJob (MkJob f) + extra ()
  | Succ k => withCallback k f + 1

def capturing (n: Nat) (f: () → {Fail | e} Nat) (again: () → {Fail | e} Nat := f): {e} Nat := match n with
  | 0 => runJob (MkJob f) + runJob (MkJob again)
  | Succ k => capturing k f + 1

def capturingNamed (n: Nat) (f: () → {Fail | e} Nat) (again: () → {Fail | e} Nat := f): {e} Nat := match n with
  | 0 => runJob (MkJob f) + runJob (MkJob again)
  | Succ k => capturingNamed k f (again := again) + 1

def twoRows (n: Nat) (f: () → {Fail | e} Nat) (g: Nat → {d} Nat) (start: Nat := 3): {e} (Nat → {d} Nat) := match n with
  | 0 => (let got := runJob (MkJob f); (m: Nat) => g (m + got + start))
  | Succ k => twoRows k f g

test "callback" := withCallback 2 seven == 10 ∧ withCallback 0 seven (extra := (() => 5)) == 12
test "capturing" := capturing 1 seven == 15 ∧ capturing 0 seven (again := refuse) == 7
test "capturing, named" := capturingNamed 1 seven == 15 ∧ capturingNamed 1 seven (again := refuse) == 8
test "two rows" :=
  (twoRows 2 seven (m => m * 2)) 1 == 22
    ∧ (twoRows 2 seven (m => m * 2) (start := 0)) 1 == 22
    ∧ (twoRows 0 seven (m => m * 2) (start := 0)) 1 == 16

def main(): {IO} () :=
  IO.print
    "${withCallback 2 seven} ${capturing 1 seven} ${capturingNamed 1 seven (again := refuse)} ${(twoRows 2 seven (m => m * 2)) 1}"
