-- A product whose second factor still waits for its type isn't computed until
-- it is known: with a large first factor that would count it down one by one,
-- and run out (SW-9443).
import Std (List, Nat, Text, byDecision)

def same: Bool := (2.pow 64 - 1) * (2.pow 64 - 1) == 5

def less: Bool := (2.pow 64 - 1) * (2.pow 64 - 1) < 5

def either: Nat := if (2.pow 64 - 1) * (2.pow 64 - 1) == 5 then 1 else 2

def before: Nat := match (2.pow 64 - 1) * (2.pow 64 - 1) with
  | 0 => 0
  | Succ n => n

def shown: Text := "${(2.pow 64 - 1) * (2.pow 64 - 1)}"

def length: Nat := [(2.pow 64 - 1) * (2.pow 64 - 1)].length

def inner: Bool := (2.pow 40 * (2.pow 64 - 1)) * (2.pow 64 - 1) == 5

def added: Bool := 1 + 2.pow 64 * (2.pow 3 - 1) % 7 == 1

def named: Bool :=
  let square := (2.pow 64 - 1) * (2.pow 64 - 1)
  square == 5

theorem square: (2.pow 64 - 1) * (2.pow 64 - 1) = 340282366920938463426481119284349108225 := byComputing

theorem notSmall: ¬((2.pow 64 - 1) * (2.pow 64 - 1) < 5) := byDecision

test "a product of large numbers" := before == 340282366920938463426481119284349108224 && added && !same
