-- None of these is a membership `x ∈ c` writes shorter: one already written
-- so, a `contains` with a further argument, a `contains` on a `Text` or a
-- `NonEmptyList`, a user's own `contains` and `Mem`, a `List.contains` in a
-- proposition (`xs.contains x = True` is not `List.Mem x xs`: they are equal by
-- `List.memContains`), `= False` (`x ∉ s` is `Not (… = True)`, another
-- statement), a `contains` bound to a value or compared (`x ∈ s` there would
-- be a proposition), a test on a written range, and a declaration that allows the
-- lint.
import Std (List, Nat, Bool, Set, Text, NonEmptyList)

def Mine.contains (a b: Nat): Bool := a == b

def Mine.Mem (a b: Nat): Bool := a == b

def written (x: Nat) (xs: List Nat) (s: Set Nat): Bool := x ∈ xs && x ∉ s

def own (a b: Nat): Bool := Mine.contains a b || Mine.Mem a b

def text (a b: Text): Bool := a.contains b

def nonEmpty (xs: NonEmptyList Nat) (x: Nat): Bool := xs.contains x

def stored (x: Nat) (s: Set Nat): Bool :=
  let b := s.contains x
  b

def compared (x: Nat) (s: Set Nat) (b: Bool): Bool := s.contains x == b

theorem listTrue ∀ (x: Nat) (xs: List Nat) (h: xs.contains x = True): xs.contains x = True := h

theorem setFalse ∀ (x: Nat) (s: Set Nat) (h: s.contains x = False): s.contains x = False := h

def ranged (x n: Nat): Bool := (0 ..< n).contains x

@[allow "membership"]
def allowed (x: Nat) (s: Set Nat): Bool := s.contains x
