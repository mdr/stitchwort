-- Inside a partial recursive definition, a value whose type is a name for a
-- partial function, or has one inside, may call the definition (SW-9331).
import Std (Nat, Option)

def Step: Type := Nat → {Partial} Nat

def named (n: Nat): {Partial} Nat :=
  let next: Step := m => named m
  if n == 0 then 0 else next (n / 2)

def namedLocal (n: Nat): {Partial} Nat :=
  def next: Step := m => namedLocal m
  if n == 0 then 0 else next (n / 2)

def optional (n: Nat): {Partial} Nat :=
  let found: Option (Nat → {Partial} Nat) := if n > 9 then None else Some (m => optional m)
  match found with
    | None => 1
    | Some next => if n == 0 then 0 else next (n / 2)

-- `climb` is a `Step` as it is, and stays one: only `own` calls `both`.
def climb (n: Nat): {Partial} Nat := if n ≥ 5 then n else climb (n + 1)

def run (step: Step) (n: Nat): {Partial} Nat := step n

def both (n: Nat): {Partial} Nat :=
  let plain: Step := climb
  let own: Option Step := Some (m => both m)
  match own with
    | None => 1
    | Some next => if n == 0 then run plain n else next (n / 2)

test "a named type" := named 9 == 0
test "a named type of a local definition" := namedLocal 9 == 0
test "inside another type" := optional 9 == 0
test "beside one that stays as it is" := both 9 == 5
