-- `cases found then …` where `found` is a call whose `[auto]` argument is
-- still being worked out: it is found at the end of the declaration, after the
-- cases are split. Each of these ended in E-MALFORMED, "unsolved
-- metavariable", when the split asked for the call's type (SW-8689).
import Std (Bool, List, Nat, Option)

type Found (a: Type) = { got: Option a, by: Nat }

def small (most: Nat) [auto fits: most <= 9] (m: Nat): Option Nat := if m == most then None else Some m

def smaller (most: Nat) [auto fits: most <= 9] (m: Nat): Found Nat := { got = small most m, by = most }

def says (found: Option Nat): Bool := match found with
  | None => True
  | Some _ => True

theorem ofCall ∀ (m: Nat): says (small 4 m) = True :=
  let found := small 4 m
  cases found then byComputing

theorem ofField ∀ (m: Nat): says (smaller 4 m).got = True :=
  let found := (smaller 4 m).got
  cases found then byComputing

--| No value is named: the split finds the call in the goal.
theorem unnamed ∀ (m: Nat) (rule: Bool → Prop) (all: ∀ (b: Bool) => rule b): rule (says (small 4 m)) ∧ m = m :=
  let found := small 4 m
  let holds: rule (says found) := cases then (all _)
  (holds, byComputing)

--| A `cases` in the tail, whose own tail leaves `_` to the goal.
theorem nested ∀ (m: Nat) (rule: Bool → Prop) (all: ∀ (b: Bool) => rule b) (more: Bool):
    rule (says (small 4 m) && more) :=
  let found := small 4 m
  cases found then cases then (all _)
