-- The same by hand: what `cases` was to find is the first of five.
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

theorem parts ∀ (xs ys: List a): (xs ++ ys).isEmpty ↔ xs.isEmpty ∧ ys.isEmpty := cases
theorem guard ∀ (c: Bool) (x: a) (none: (if c then [x] else []).isEmpty): c = False := cases c

theorem skilled ∀ (rota: List Duty) (shift: Shift) (person: Person) (none: (objections rota shift person).isEmpty):
    shift.skill ∈ person.skills :=
  (guard _ _ ((parts _ _).forward none).left).read
