-- `cases` goes past a call that is sealed here where its home says, for every
-- call, what it is (SW-8487).
namespace Visits
import Doors (Doors)
import Rooms (Pass)
import Std (Bool, Nat)

--| Answers from a list of what each door is, and counts who came in.
def visited (isOpen: Nat → Bool) (count: Nat) (prog: () → {Doors} a): (Nat, a) :=
  let go: Nat → (Nat, a) :=
    handle prog() with
      | return result => count => (count, result)
      | Doors.isOpen room, resume => count => resume (isOpen room) count
      | Doors.enter key, resume => count => resume 1 (count + 1)
  go count

--| Under an `∃`: this proof knows nothing of the key.
theorem oneVisit ∀ (isOpen: Nat → Bool) (count room: Nat) (pass: Pass):
    (visited isOpen count (() => pass.visiting room (() => 3))).fst = (if isOpen room then count + 1 else count) :=
  cases

--| One after another, one inside another, and one in a case only.
theorem moreVisits ∀ (isOpen: Nat → Bool) (count room other: Nat) (pass: Pass):
    (visited isOpen count (() =>
      let first := pass.visiting room (() => pass.visiting other (() => 3))
      if first == 0 then pass.visiting other (() => first) else first)).fst
      = (if isOpen room then (if isOpen other then count + 2 else count + 1)
         else if isOpen other then count + 1
         else count) :=
  cases

--| Without an `∃`.
theorem cappedIsLess ∀ (most n: Nat): Pass.capped most n ≤ most := cases

--| `t` sees the call as what it is.
theorem cappedThen ∀ (rule: Nat → Prop) (most n: Nat) (small: n ≤ most → rule n) (large: ¬(n ≤ most) → rule most):
    rule (Pass.capped most n) :=
  cases then byFacts
