-- expect-error: E-CASES
-- What `cases` left open first shows that the goal is false: an empty rota and
-- a person with one skill who is never away. So it stops there, and says that
-- case, and doesn't try the other ways to split, for 130 million steps.
-- (SW-9370)
import Std (List, Nat, Text)

type Shift = { day: Nat, start: Nat, skill: Text }

type Person = { name: Text, skills: List Text, away: List Nat }

type Duty = { shift: Shift, person: Person }

def own (rota: List Duty) (person: Person): List Shift := rota.filter (.person == person) |> .map .shift

def objections (rota: List Duty) (shift: Shift) (person: Person): List Nat := [
  if shift.skill ∉ person.skills => 1,
  if shift.day ∈ person.away => 2,
  if shift ∈ own rota person => 3,
  if (own rota person).length >= 5 => 4,
  for other in own rota person, if other != shift, if other.start < shift.start + 8 => 5
]

theorem isAway ∀ (rota: List Duty) (shift: Shift) (person: Person) (none: (objections rota shift person).isEmpty):
    shift.day ∈ person.away :=
  cases
