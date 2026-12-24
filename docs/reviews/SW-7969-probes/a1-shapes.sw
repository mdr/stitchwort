-- (a) Functions given a total row that have defaults: alone, not recursive, a default from earlier parameters, from two, in a handler, kept as a value.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def alone (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => alone k f + 1

def once (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := runJob (MkJob f) + start

def earlier (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := n + 1): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => earlier k f + start

def twoCaptured (n m: Nat) (f: () → {Fail | e} Nat) (start: Nat := n * 10 + m) (step: Nat := start + n): {e} Nat :=
  match n with
    | 0 => runJob (MkJob f) + start + step
    | Succ k => twoCaptured k m f (step := step) + 1

def middle (n: Nat) (start: Nat := 5) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => middle k f + 1

def inHandler (n: Nat): Nat := Fail.orElse 99 (() => alone n refuse + alone n seven (start := 0))

def kept (ns: List Nat): List Nat :=
  let plain := (n: Nat) => alone n seven
  let named := alone (start := 10)
  ns.map plain ++ ns.map (n => named n seven)

def twice (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := alone n f + alone n f (start := 0) + once f

theorem aloneTwo: alone 2 seven = 11 := byComputing

theorem aloneGiven: alone 2 seven (start := 0) = 11 := byComputing

theorem earlierTwo: earlier 2 seven = 13 := byComputing

test "alone" := alone 3 seven == 12 ∧ alone 3 refuse == 5 ∧ alone 3 seven (start := 4) == 12
test "once" := once seven == 9 ∧ once refuse (start := 1) == 1
test "earlier" := earlier 2 seven == 13 ∧ earlier 0 seven == 8 ∧ earlier 2 seven (start := 0) == 10
test "two captured" := twoCaptured 1 2 seven == 23 ∧ twoCaptured 0 3 seven (start := 1) == 9
test "middle" := middle 2 seven == 14 ∧ middle 2 seven (start := 0) == 14
test "in a handler" := inHandler 1 == 13
test "kept" := kept [0, 1] == [9, 10, 17, 10]
test "twice" := twice 1 seven == 10 + 10 + 9

def main(): {IO} () :=
  IO.print "${alone 3 seven} ${alone 3 refuse} ${once seven} ${earlier 2 seven} ${twoCaptured 1 2 seven}"
  IO.print "${middle 2 seven} ${inHandler 1} ${kept [0, 1]} ${twice 1 seven}"
