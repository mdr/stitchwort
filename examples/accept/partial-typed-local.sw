-- A local definition inside a partial recursive definition may call the
-- definition, and so may a function with its type in brackets, as a `let`
-- with its type written may (SW-9315).
import Std (Fail, Nat)

def localDef (n: Nat): {Partial} Nat :=
  def next (m: Nat): {Partial} Nat := localDef m
  if n == 0 then 0 else next (n / 2)

def bracketed (n: Nat): {Partial} Nat :=
  let next := (m => bracketed m: Nat → {Partial} Nat)
  if n == 0 then 0 else next (n / 2)

-- One inside the other, and one that calls another.
def nested (n: Nat): {Partial} Nat :=
  def outer (m: Nat): {Partial} Nat :=
    def inner (k: Nat): {Partial} Nat := nested k
    inner m
  def again (m: Nat): {Partial} Nat := outer m
  if n == 0 then 0 else again (n / 2)

-- With a parameter that every call passes on as it is, and by arms.
def scaled (by n: Nat): {Partial, Fail} Nat :=
  def next: Nat → {Partial, Fail} Nat
    | Zero => Fail.fail "zero"
    | Succ less => scaled by less
  if n == by then by else next n

def mapped (n: Nat): {Partial} Nat :=
  if n == 0 then 1 else ([n / 2, n / 3].map (m => mapped m: Nat → {Partial} Nat)).sum

test "a local definition" := localDef 9 == 0
test "a type in brackets" := bracketed 9 == 0
test "nested" := nested 9 == 0
test "scaled" := Fail.orElse 5 (() => scaled 7 9) == 7
test "scaled to zero" := Fail.orElse 5 (() => scaled 7 6) == 5
test "mapped" := mapped 3 == 4
