-- (d) Three and four members, the one that needs the total row first, in the middle and last.
import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7

def refuse(): {Fail} Nat := Fail.fail "no job"

-- Needs it: the first.
def a1 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => a2 k f + 1

def a2 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 2
  | Succ k => a3 k f + 1

def a3 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 3
  | Succ k => a1 k f + 1

-- The middle one.
def b1 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 1
  | Succ k => b2 k f + b3 k f

def b2 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => b3 k f + 1

def b3 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 3
  | Succ k => b1 k f + 1

-- Four: the second and the fourth, the first calls only the fourth and the
-- third only the second.
def c1 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 1
  | Succ k => c4 k f + 1

def c2 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f)
  | Succ k => c1 k f + 1

def c3 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => 3
  | Succ k => c2 k f + 1

def c4 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f) + 4
  | Succ k => c3 k f + 1

-- Four, every one needs it, each calls the next.
def d1 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f) + 1
  | Succ k => d2 k f + 1

def d2 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f) + 2
  | Succ k => d3 k f + 1

def d3 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f) + 3
  | Succ k => d4 k f + 1

def d4 (n: Nat) (f: () → {Fail | e} Nat): {e} Nat := match n with
  | 0 => runJob (MkJob f) + 4
  | Succ k => d1 k f + 1

test "a" := a1 3 seven == 10 ∧ a1 2 seven == 5 ∧ a1 3 refuse == 3
test "b" := b1 2 seven == 6 ∧ b1 2 refuse == 6 ∧ b1 3 seven == 14 ∧ b1 3 refuse == 7
test "c" := c1 3 seven == 10 ∧ c1 1 seven == 12 ∧ c1 1 refuse == 5
test "d" := d1 0 seven == 8 ∧ d1 1 seven == 10 ∧ d1 2 seven == 12 ∧ d1 3 seven == 14 ∧ d1 3 refuse == 7

def main(): {IO} () :=
  IO.print "${a1 3 seven} ${a1 2 seven} ${a1 3 refuse} ${b1 2 seven} ${b1 2 refuse}"
  IO.print
    "${c1 3 seven} ${c1 1 seven} ${c1 1 refuse} ${d1 0 seven} ${d1 1 seven} ${d1 2 seven} ${d1 3 seven} ${d1 3 refuse}"
