-- None of these is a membership `x ∈ c` writes shorter: one already written
-- so, a `contains` with a further argument, a `contains` on a `Text` or a
-- `NonEmptyList`, a user's own `contains` and `Mem`, a `List.contains` in a
-- proposition (`xs.contains x = True` is not `List.Mem x xs`: they are equal by
-- `List.memContains`), `= False` (`x ∉ s` is `Not (… = True)`, another
-- statement), a `contains` bound to a value or compared (`x ∈ s` there would
-- be a proposition), a test on a written range, a `contains` checked before
-- the type of what it is called on is known, or before the type expected is
-- (`x ∈ c` reads both where it stands: with the container unknown it is
-- `List.Mem`, and with nothing expected a proposition, so there it would be
-- another term or none), a `NonEmptyList.Mem` of a record literal (`x ∈ { head =
-- x, tail = rest }` has no type to read the record at), and a declaration that
-- allows the lint.
import Std (List, Nat, Bool, Set, Text, NonEmptyList, Unit)

theorem ofLiteral ∀ (x: Nat) (rest: List Nat)
    (h: NonEmptyList.Mem x { head = x, tail = rest }):
    NonEmptyList.Mem x { head = x, tail = rest } :=
  h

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

def both [a b: Type] (f g: b → a) (x: b): a := f x

-- `t` is a set only once `s` is read, after the lambda.
def lateContainer (y: Nat) (s: Set Nat): Bool := both (t => y == 0 || t.contains y) (_ => False) s

def cost [a: Type] (cond: Bool) (ifTrue ifFalse: Unit → a) (trueTime falseTime: Unit → Nat): Nat :=
  if cond then trueTime () else falseTime ()

-- The first thunk says what `a` is; `(_ => y ∈ s)` would make it a
-- proposition, and `False` then `False = True`.
theorem lateResult ∀ (x y: Nat) (s: Set Nat): cost (x ∈ s) (_ => s.contains y) (_ => False) (_ => 1) (_ => 0) ≤ 1 :=
  match x ∈ s with
    | True => byComputing
    | False => byComputing

@[allow "membership"]
def allowed (x: Nat) (s: Set Nat): Bool := s.contains x
