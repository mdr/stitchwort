-- A `match` whose arms are functions, given to a parameter whose abilities are
-- open, says what they are, also where it is on a variable, on which they could
-- have depended (SW-8227).
import Std (Emit, Fail, List, Nat, Text)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n
def told (n: Nat): {Emit Text} Nat := (Emit.emit "told"; n)

def apply (f: Nat → {e} Nat) (n: Nat): {e} Nat := f n

def named (b: Bool): {Fail} Nat :=
  apply
    (match b with
      | True => small
      | False => small)
    3

def oneOf (b: Bool) (n: Nat): {Fail} Nat :=
  apply
    (match b with
      | True => (k => small k)
      | False => (k => k + 1))
    n

def onTwo (b c: Bool): {Fail, Emit Text} Nat :=
  apply
    (match b, c with
      | True, _ => (k => small k)
      | False, True => (k => told k)
      | False, False => (k => k))
    3

def nested (b c: Bool) (n: Nat): {Fail} Nat :=
  apply
    (match b with
      | True =>
        (match c with
          | True => (k => small k)
          | False => (k => k))
      | False => (k => k + 1))
    n

def mapped (b: Bool) (xs: List Nat): {Fail} List Nat :=
  xs.map
    (match b with
      | True => (k => small k)
      | False => (k => k + 1))

def pure (b: Bool): Nat :=
  apply
    (match b with
      | True => (k => k)
      | False => (k => k + 1))
    3

test "the arm that performs" := Fail.orElse 0 (() => oneOf True 3) == 3
test "and fails" := Fail.orElse 0 (() => oneOf True 12) == 0
test "the arm that doesn't" := Fail.orElse 0 (() => oneOf False 12) == 13
test "in an arm" := Fail.orElse 0 (() => nested True False 12) == 12
test "mapped" := Fail.orElse [] (() => mapped True [1, 2]) == [1, 2]
test "pure" := [pure True, pure False] == [3, 4]
