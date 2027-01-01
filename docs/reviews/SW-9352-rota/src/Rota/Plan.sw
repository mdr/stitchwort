-- Finding a rota: the one description of the problem that every command searches.
namespace Rota.Plan
import Rota (..)
import Rota.Choose (Choose)
import Rota.Choose.Choose (giveUp, pick)
import Std (List, Nat)

-- Why a person can't take a shift.
type Objection =
  | Unskilled
  | Away
  | AlreadyOn
  | HasEnough (shifts: Nat)
  | TooClose (other: Shift)
  | TooManyNights
  | NotWith (other: Name)

-- A shift that can't be filled: how many duties had been given out by then,
-- and what stands against each person.
type Stuck = { shift: Shift, placed: Nat, why: List (Name, List Objection) }

-- What stands against giving `person` this shift as well as what `rota` has.
def Rules.objections (rules: Rules) (rota: Rota) (shift: Shift) (person: Person): List Objection :=
  let own := rota.shiftsOf person
  [
    if shift.skill ∉ person.skills => Unskilled,
    if shift.day ∈ person.away => Away,
    if shift ∈ own => AlreadyOn,
    if own.length >= rules.shiftsEach => HasEnough own.length,
    for other in own, if other != shift, if !(shift.restedFrom other rules.restHours) => TooClose other,
    if tooManyInRow rules.nightsInRow (nightsOf [shift, ..own]) => TooManyNights,
    for duty in rota, if duty.shift.overlaps shift, if rules.keepsApart person.name duty.person.name => NotWith
        duty.person.name
  ]

-- Each item with those after it.
def withLater: List a → List (a, List a)
  | [] => []
  | [x, ..rest] => [(x, rest), ..withLater rest]

-- Puts `needs` of `people` on the shift. Each is chosen from those after the
-- one before, so that a team comes up once and not in every order.
def Problem.team (problem: Problem) (shift: Shift) (needs: Nat) (people: List Person) (rota: Rota):
    {Choose (Person, List Person) Stuck} Rota :=
  match needs with
    | 0 => rota
    | Succ needs =>
      let willing := withLater people |> .filter ((person, _) => (problem.rules.objections rota shift person).isEmpty)
      if willing.isEmpty then giveUp (problem.stuck shift rota)
      let (person, later) := pick willing
      problem.team shift needs later [{ shift, person }, ..rota]

def Problem.stuck (problem: Problem) (shift: Shift) (rota: Rota): Stuck := {
  shift,
  placed = rota.length,
  why = problem.people.map (person => (person.name, problem.rules.objections rota shift person))
}

-- Who is asked first: those who didn't wish for the day off, and of them those
-- with the fewest shifts.
def reluctance (rota: Rota) (shift: Shift) (person: Person): (Nat, Nat) :=
  (if shift.day ∈ person.wishes then 1 else 0, (rota.shiftsOf person).length)

-- Fills the shifts in turn, offering each to the least reluctant first.
def Problem.fill (problem: Problem) (shifts: List Shift) (rota: Rota): {Choose (Person, List Person) Stuck} Rota :=
  match shifts with
    | [] => rota
    | [shift, ..rest] =>
      let people := problem.people.sortOn (reluctance rota shift)
      problem.fill rest (problem.team shift shift.needs people rota)

-- The people who could do the shift if it were the only one.
def Problem.candidates (problem: Problem) (shift: Shift): List Person :=
  problem.people.filter (person => (problem.rules.objections [] shift person).isEmpty)

-- A rota for the problem: the shifts with the fewest people to spare go first.
def Problem.plan (problem: Problem): {Choose (Person, List Person) Stuck} Rota :=
  problem.fill (problem.shifts.sortOn (shift => (problem.candidates shift).length - shift.needs)) []

def Stuck.further (one other: Stuck): Bool := one.placed > other.placed
