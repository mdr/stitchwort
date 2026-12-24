-- Functions that call each other, where a later one of them needs its row
-- `{e}` total (it runs a callback kept in a record under `Fail.orElse`),
-- after an earlier one that calls it has been checked (SW-7923). The
-- earlier ones are checked again, so their calls fit the later one's type.
-- The same function alone, calling itself, was always accepted.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

-- Two functions: the second needs the total row.
def evens (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k =>
    odds k f
      + (match k + 1 with
        | 0 => 4
        | Succ j => j)

def odds (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k =>
    evens k f
      + (match k + 2 with
        | 0 => 4
        | Succ j => j)

-- Three: the last needs it, the middle one calls the last, and the first
-- never names it.
def first (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 1
  | Succ k => second k f + 1

def second (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 2
  | Succ k => third k f + 1

def third (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => first k f + 1

-- The earlier one's call is inside a `match` of its own.
def ping (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 0
  | Succ k =>
    match k with
      | 0 => 5
      | Succ j => pong j f + 1

def pong (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => ping k f + 1

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

-- Run by the fast runtime, the reference evaluator and `run --js`, which
-- must print the same: 11 4 9 2 10.
def main(): {IO} () :=
  IO.print
    (Nat.toText (evens 3 seven)
      ++ " "
      ++ Nat.toText (evens 3 refuse)
      ++ " "
      ++ Nat.toText (first 2 seven)
      ++ " "
      ++ Nat.toText (first 2 refuse)
      ++ " "
      ++ Nat.toText (ping 5 seven))

test "evens runs the job" := evens 3 seven == 11
test "evens with a job that fails" := evens 3 refuse == 4
test "three functions" := first 2 seven == 9
test "three functions, the job fails" := first 2 refuse == 2
test "a call inside a match" := ping 5 seven == 10
