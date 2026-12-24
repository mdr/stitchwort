-- (a, b) Groups: each member with defaults, a member that isn't retyped (no row variable), a retype on a second restart, three members.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

def evens (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 1): {e} Nat := match n with
  | 0 => start
  | Succ k => odds k f (start := start) + 1

def odds (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {e} Nat := match n with
  | 0 => runJob (MkJob f) + start
  | Succ k => evens k f + 1

-- `fixed` has no row variable, so it is never retyped; the other two are.
def fixed (n: Nat) (bonus: Nat := 100): Nat := match n with
  | 0 => bonus
  | Succ k => left k seven + 1

def left (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := n): {e} Nat := match n with
  | 0 => start
  | Succ k => right k f (scale := 2) + fixed k (bonus := 0)

def right (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 4) (scale: Nat := 1): {e} Nat := match n with
  | 0 => (runJob (MkJob f) + start) * scale
  | Succ k => left k f + 1

-- Each calls the next; only the last runs the job, and every one has a default.
def p1 (n: Nat) (f: () → {Fail | e} Nat) (a: Nat := 1): {e} Nat := match n with
  | 0 => a
  | Succ k => p2 k f + a

def p2 (n: Nat) (f: () → {Fail | e} Nat) (b: Nat := n + 2): {e} Nat := match n with
  | 0 => b
  | Succ k => p3 k f + b

def p3 (n: Nat) (f: () → {Fail | e} Nat) (c: Nat := 3): {e} Nat := match n with
  | 0 => runJob (MkJob f) + c
  | Succ k => p1 k f (a := c) + 1

theorem evensThree: evens 3 seven = 11 := byComputing

test "evens" := evens 3 seven == 11 ∧ evens 3 refuse (start := 4) == 4 ∧ odds 0 seven == 9 ∧ evens 2 seven == 3
test "fixed" := fixed 0 == 100 ∧ fixed 2 == 23 ∧ left 2 seven == 2 ∧ right 0 seven (scale := 3) == 33
test "three" := p1 2 seven == 14 ∧ p1 0 seven (a := 9) == 9 ∧ p3 1 seven == 4 ∧ p2 1 refuse == 6

def main(): {IO} () :=
  IO.print
    "${evens 3 seven} ${odds 0 seven} ${fixed 2} ${left 2 seven} ${right 0 seven (scale := 3)} ${p1 2 seven} ${p3 1 seven} ${p2 1 refuse}"
