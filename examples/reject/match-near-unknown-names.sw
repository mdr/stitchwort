-- expect-error: E-UNKNOWN-NAME
-- A `match` on a call that the goal has with another argument, where the arms have
-- names that mean nothing: each is told, with what the goal has (SW-9093).
import Std (Bool, Eq, Nat)

def busy (day spare: Nat): Bool := match day with
  | Zero => False
  | Succ before => busy before (spare + 1)

opaque def Fine (n: Nat): Prop := n = n

def Says (busy: Bool) (n: Nat): Prop := if busy then n = n else Fine n

theorem bothUnknown ∀ (n m: Nat): Says (busy n (m + 5)) n := match busy n m with
  | True => nosuch
  | False => other n

-- One unknown, one wrong for the goal it has.
theorem oneUnknown ∀ (n m: Nat): Says (busy n (m + 5)) n := match busy n m with
  | True => nosuch
  | False => n

-- On nothing like what the goal has.
theorem elsewhere ∀ (n m: Nat): Says (busy n (m + 5)) n := match n < m with
  | True => nosuch
  | False => other

-- On what it has: only the names.
theorem right ∀ (n m: Nat): Says (busy n (m + 5)) n := match busy n (m + 5) with
  | True => nosuch
  | False => other
