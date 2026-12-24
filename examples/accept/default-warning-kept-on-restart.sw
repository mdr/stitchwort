-- expect-warning: W-NO-EFFECT
-- A warning in a parameter's default value is reported once, however often the group's bodies are checked again because a member was given a total row: when only a caller was stale, when the defaults were made again, when both happened, and when three members are retyped one after another. Each default below has one line that does nothing, and each body one more.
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

def evens (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 4; 1)): {e} Nat := match n with
  | 0 => start
  | Succ k =>
    k + 5
    odds k f + 1

def odds (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 6; 2)): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k =>
    k + 7
    evens k f + 1

def ping (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 8; 1)): {e} Nat := match n with
  | 0 => start
  | Succ k =>
    k + 9
    pong k f + 1

def pong (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k =>
    k + 10
    ping k f + 1

def first (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 11; 1)): {e} Nat := match n with
  | 0 => start
  | Succ k =>
    k + 12
    second k f + 1

def second (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 13; 2)): {e} Nat := match n with
  | 0 => start
  | Succ k =>
    k + 14
    third k f + 1

def third (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := (n + 15; 3)): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k =>
    k + 16
    first k f + 1

test "a stale caller only" := fixed 2 == 108
test "the defaults made again" := evens 3 seven == 12
test "a stale caller, then the defaults" := ping 3 seven == 10
test "three members in turn" := first 2 seven == 12

def main(): {IO} () := IO.print "${fixed 2} ${evens 3 seven} ${ping 3 seven} ${first 2 seven}"
