-- A name written three times compares each later occurrence with the
-- first: `(a, a, a)` is `(a, b, c) if a = b ∧ a = c`. Depth doesn't matter,
-- and a name bound in an or-pattern counts once, compared with a later
-- occurrence outside it (docs/proposals/equality-patterns.md §2.5).
import Std (Bool, Either, Nat, Option)

def allSame: (Nat, Nat, Nat) → Bool
  | (a, a, a) => True
  | _ => False

@[allow "guard-repeat"]
def allSameByHand: (Nat, Nat, Nat) → Bool
  | (a, b, c) if a = b ∧ a = c => True
  | _ => False

theorem sameTerm: allSame = allSameByHand := byComputing

test "three equal" := allSame (4, 4, 4)

test "the last differs" := !allSame (4, 4, 5)

test "the middle differs" := !allSame (4, 5, 4)

def sameInside: Option (Nat, Nat) → Bool
  | Some (x, x) => True
  | _ => False

test "equal inside a constructor" := sameInside (Some (2, 2)) && !sameInside (Some (2, 3))

-- Either side, equal to what the option holds.
def held: Either Nat Nat → Option Nat → Bool
  | (Left a | Right a), Some a => True
  | _, _ => False

test "or-pattern then a repeat" := held (Left 3) (Some 3) && held (Right 3) (Some 3)

test "or-pattern, different" := !held (Left 3) (Some 4)

-- The or-pattern after the first occurrence: each alternative compares.
def heldAfter: Option Nat → Either Nat Nat → Bool
  | Some a, (Left a | Right a) => True
  | _, _ => False

test "a repeat inside an or-pattern" := heldAfter (Some 5) (Right 5) && !heldAfter (Some 5) (Left 6)
