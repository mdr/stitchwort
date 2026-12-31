-- A helper inside a partial recursive definition may call the definition with
-- its type written, as it may without (SW-9303).
import Std (Fail, List, Nat)

def untyped (n: Nat): {Partial} Nat :=
  let next := m => untyped m
  if n == 0 then 0 else next (n / 2)

def typed (n: Nat): {Partial} Nat :=
  let next: Nat → {Partial} Nat := m => typed m
  if n == 0 then 0 else next (n / 2)

def failing (n: Nat): {Partial, Fail} Nat :=
  let next: Nat → {Partial, Fail} Nat := m => failing m
  if n == 0 then Fail.fail "zero" else next (n / 2)

-- One inside the other.
def nested (n: Nat): {Partial} Nat :=
  let outer: Nat → {Partial} Nat := m =>
    let inner: Nat → {Partial} Nat := k => nested k
    inner m
  if n == 0 then 0 else outer (n / 2)

def mapped (n: Nat): {Partial} Nat :=
  let next: Nat → {Partial} Nat := m => mapped m
  if n == 0 then 1 else ([n / 2, n / 3].map next).sum

-- With a parameter that every call passes on as it is.
def scaled (by n: Nat): {Partial} Nat :=
  let next: Nat → {Partial} Nat := m => scaled by m
  if n == 0 then by else next (n / 2)

test "the types change nothing" := typed 9 == untyped 9
test "failing" := Fail.orElse 5 (() => failing 9) == 5
test "nested" := nested 9 == 0
test "mapped" := mapped 3 == 4
test "a fixed parameter" := scaled 7 9 == 7
