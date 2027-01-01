-- One fact out of a list that is empty: the first item's condition is false.
-- `cases` splits the list of duties, the people, the texts, for 20,000,000 steps.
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

theorem skilled ∀ (rota: List Duty) (shift: Shift) (person: Person) (none: (objections rota shift person).isEmpty):
    shift.skill ∈ person.skills :=
  cases
