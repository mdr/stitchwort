-- A function whose body needs its row variable total (it hands a computation in `{e}` to a pure helper) keeps its parameter defaults: alone, as the first member of a group, and as a later member whose sibling was checked before it. Each has a default that is a constant, one that uses an earlier parameter, and one whose type mentions the row.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def alone (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2)
    (step: Nat := n + start) (other: () → {Fail | e} Nat := f):
    {e} Nat :=
  match n with
    | 0 => runJob (MkJob f) + runJob (MkJob other) + start + step
    | Succ k => alone k f (start := start) + 1

test "alone, all omitted" := alone 3 seven == 21
test "alone, the first given" := alone 3 refuse (start := 4) == 11
test "alone, the later ones given" := alone 0 seven (step := 10) (other := refuse) == 19
test "alone, all given" := alone 0 seven (start := 1) (step := 1) (other := refuse) == 9

def odds (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2) (other: () → {Fail | e} Nat := f): {e} Nat := match n with
  | 0 => runJob (MkJob f) + runJob (MkJob other) + start
  | Succ k => evens k f + 1

def evens (n: Nat) (f: () → {Fail | e} Nat) (bonus: Nat := n * 2): {e} Nat := match n with
  | 0 => bonus + 1
  | Succ k => odds k f (start := bonus) + 1

test "first member, all omitted" := odds 0 seven == 16
test "first member, one given" := odds 0 refuse (start := 5) == 5
test "first member, the other given" := odds 0 refuse (other := seven) == 9
test "first member, through its sibling" := odds 3 seven == 4
test "its sibling, omitted" := evens 1 seven == 17
test "its sibling, given" := evens 1 seven (bonus := 10) == 25

def halves (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 1): {e} Nat := match n with
  | 0 => start
  | Succ k => wholes k f + 1

def wholes (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := n + 2) (other: () → {Fail | e} Nat := f): {e} Nat :=
  match n with
    | 0 => runJob (MkJob other) + start
    | Succ k => halves k f (start := start) + 1

test "later member, all omitted" := wholes 0 seven == 9
test "later member, one given" := wholes 1 seven (start := 9) == 10
test "later member, the other given" := wholes 0 refuse (other := seven) == 9
test "later member, through its sibling" := halves 1 seven == 10
test "the earlier member, given" := halves 0 refuse (start := 6) == 6
test "the earlier member, omitted" := halves 2 refuse == 5

def main(): {IO} () :=
  IO.print
    "${alone 3 seven} ${alone 3 refuse (start := 4)} ${odds 0 seven} ${evens 1 seven (bonus := 10)} ${wholes 0 seven} ${halves 2 refuse}"
