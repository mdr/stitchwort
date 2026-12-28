namespace Probe

import Std (Nat, Int, List, Text, byDecision)

-- Subtraction: say it both ways round, with addition.
def within (a b tolerance: Nat): Prop := a ≤ b + tolerance ∧ b ≤ a + tolerance

theorem farIsNotWithin: ¬within 0 1000000 1 := byDecision

-- Subtraction: or take the fact that makes `-` exact.
theorem refund ∀ (balance cost: Nat) (enough: cost ≤ balance): (balance - cost) + cost = balance := arithmetic

-- A constant in a pattern: compare in a condition.
def limit: Nat := 100

def atLimit (n: Option Nat): Bool := match n with
  | Some m if m == limit => True
  | _ => False

theorem belowIsNotAtLimit: atLimit (Some 7) = False := byComputing

theorem limitIsAtLimit: atLimit (Some 100) = True := byComputing

-- "If it answers, the answer is small" needs "and it does answer" beside it.
def parseAge (text: Text): Option Nat := match text.toNat with
  | Some age if age < 150 => Some age
  | _ => None

theorem ageSmall ∀ (text: Text) (age: Nat) (parsed: parseAge text = Some age): age < 150 := cases

theorem parseAgeExample: parseAge "42" = Some 42 := byComputing

-- "Everything kept is small" needs "and it keeps things" beside it: at least an example.
def smallOnes (xs: List Nat): List Nat := xs.filter (x => x < 10)

theorem smallOnesSmall ∀ (xs: List Nat) (x: Nat) (kept: x ∈ smallOnes xs): x < 10 :=
  (List.memFilter xs (y => y < 10) kept).right.read

theorem smallOnesExample: smallOnes [3, 12, 7] = [3, 7] := byComputing

-- `∃`: say what the witness must be, so the easy one doesn't do.
def HasProperDivisor (n: Nat): Prop := ∃ (d: Nat) => 1 < d ∧ d < n ∧ n % d = 0

theorem nineHasOne: HasProperDivisor 9 := (3, byDecision, byDecision, byComputing)

-- Division: take the fact that the divisor isn't zero, and say what happens at zero.
theorem remainderSmall ∀ (n d: Nat) (pos: d ≠ 0): n % d < d := Nat.modLt n d

-- `Int` to `Nat`: the checked conversion says when there is no such number.
def balanceAfter (balance cost: Int): Option Nat := (balance - cost).toNatChecked

theorem overdraftRefused: balanceAfter 5 8 = None := byComputing
