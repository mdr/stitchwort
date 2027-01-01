-- Checking a rota that somebody has written: each rule it breaks.
namespace Rota.Check
import Rota (..)
import Std (List, Nat)

type Broken =
  | WrongNumber (shift: Shift) (working: Nat)
  | Twice (duty: Duty)
  | Unskilled (duty: Duty)
  | Away (duty: Duty)
  | TooManyShifts (person: Person) (shifts: Nat)
  | TooClose (person: Person) (one other: Shift)
  | TooManyNights (person: Person)
  | Together (shift: Shift) (one other: Person)

def Problem.broken (problem: Problem) (rota: Rota): List Broken := [
  for shift in problem.shifts, let working := (rota.peopleOn shift).length, if working != shift.needs => WrongNumber
      shift working,
  for (one, other) in rota.pairs, if one == other => Twice one,
  for duty in rota, if duty.shift.skill ∉ duty.person.skills => Unskilled duty,
  for duty in rota, if duty.shift.day ∈ duty.person.away => Away duty,
  for person in problem.people, let shifts := (rota.shiftsOf person).length, if shifts
    > problem.rules.shiftsEach => TooManyShifts person shifts,
  for (one, other) in rota.pairs, if one.person == other.person, if one.shift != other.shift, if !(one.shift.restedFrom
      other.shift problem.rules.restHours) => TooClose one.person one.shift other.shift,
  for person in problem.people, if tooManyInRow problem.rules.nightsInRow
    (nightsOf (rota.shiftsOf person)) => TooManyNights person,
  for (one, other) in rota.pairs, if one.shift.overlaps other.shift, if problem.rules.keepsApart one.person.name
      other.person.name => Together one.shift one.person other.person
]
