-- What the rules mean: the statements that the proofs are about.
namespace Rota.Spec
import Rota (..)
import Std (List, Nat)

def Rested (one other: Shift) (hours: Nat): Prop :=
  one.ends + hours * 60 ≤ other.begins ∨ other.ends + hours * 60 ≤ one.begins

def Overlap (one other: Shift): Prop := one.begins < other.ends ∧ other.begins < one.ends

def KeptApart (rules: Rules) (one other: Person): Prop :=
  (one.name, other.name) ∈ rules.apart ∨ (other.name, one.name) ∈ rules.apart

def WorksNight (rota: Rota) (person: Person) (day: Nat): Prop :=
  ∃ (duty ∈ rota) => duty.person = person ∧ duty.shift.isNight ∧ duty.shift.day.index = day

-- No duty of the rota is against a rule; some shifts may still want people.
type Allowed (problem: Problem) (rota: Rota): Prop = {
  known: ∀ (duty ∈ rota) => duty.shift ∈ problem.shifts ∧ duty.person ∈ problem.people,
  once: List.Distinct rota,
  skilled: ∀ (duty ∈ rota) => duty.shift.skill ∈ duty.person.skills,
  present: ∀ (duty ∈ rota) => duty.shift.day ∉ duty.person.away,
  notTooMany: ∀ (person: Person) => (rota.shiftsOf person).length ≤ problem.rules.shiftsEach,
  rested: ∀ (one other ∈ rota) => one.person = other.person
    → one.shift ≠ other.shift
    → Rested one.shift other.shift problem.rules.restHours,
  -- Among any `nightsInRow + 1` days in a row there is one without a night.
  nights: ∀ (person: Person) (first: Nat) => ∃ (later: Nat) => later ≤ problem.rules.nightsInRow
    ∧ ¬WorksNight rota person (first + later),
  apart: ∀ (one other ∈ rota) => one ≠ other
    → Overlap one.shift other.shift
    → ¬KeptApart problem.rules one.person other.person
}

-- The rota keeps every rule, and each shift has the people it needs.
type Keeps (problem: Problem) (rota: Rota): Prop = {
  allowed: Allowed problem rota,
  filled: ∀ (shift ∈ problem.shifts) => (rota.peopleOn shift).length = shift.needs
}
