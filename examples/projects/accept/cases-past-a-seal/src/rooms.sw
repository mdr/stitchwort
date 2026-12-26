-- An abstract type whose functions are sealed outside this namespace, with a
-- theorem for each that says what every call of it is.
namespace Rooms
import Doors (Doors, through)
import Std (Bool, Nat)

--| Opens doors. Its number is known only here.
abstract type Pass = { number: Nat }

--| Visits a room with `pass`.
def Pass.visiting (pass: Pass) (room: Nat) (visit: () → {Doors} Nat): {Doors} Nat := through pass.number room visit

--| Which key a pass is stays hidden, and what is done with it doesn't.
theorem Pass.visitingIs: ∃ (key: Pass → Nat) => ∀ (pass: Pass) (room: Nat) (visit: () → {Doors} Nat) => Pass.visiting
        pass room visit
      = through (key pass) room visit :=
  Witness (.number) (_ _ _ => byComputing)

--| A sealed function with nothing to hide: its theorem has no `∃`.
def Pass.capped (most n: Nat): Nat := if n <= most then n else most

theorem Pass.cappedIs ∀ (most n: Nat): Pass.capped most n = (if n <= most then n else most) := byComputing
