-- The model: people, shifts, rules, and a rota, which says who works what.
namespace Rota
import Std (List, Nat, Text)

type Day = | Mon | Tue | Wed | Thu | Fri | Sat | Sun

type Name = new Text

type Skill = new Text

-- `wishes` are days that the person would like to have off.
type Person = {
  name: Name,
  skills: List Skill,
  away: List Day := [],
  wishes: List Day := []
}

-- `start` is in minutes after midnight and `length` in minutes, so a shift may
-- end on the next day. `needs` is how many people it takes.
type Shift = { day: Day, start: Nat, length: Nat, skill: Skill, needs: Nat }

type Rules = {
  shiftsEach: Nat := 5,
  restHours: Nat := 11,
  nightsInRow: Nat := 2,
  apart: List (Name, Name) := []
}

type Problem = { people: List Person, shifts: List Shift, rules: Rules }

-- One person on one shift.
type Duty = { shift: Shift, person: Person }

type Rota = List Duty

def minutesInDay: Nat := 1440

-- When a shift begins and ends, in minutes from the start of the week.
def Shift.begins (shift: Shift): Nat := shift.day.index * minutesInDay + shift.start

def Shift.ends (shift: Shift): Nat := shift.begins + shift.length

-- A night shift goes on past midnight.
def Shift.isNight (shift: Shift): Bool := minutesInDay < shift.start + shift.length

def Shift.overlaps (one other: Shift): Bool := one.begins < other.ends && other.begins < one.ends

-- Whether one of the two ends at least `hours` before the other begins.
def Shift.restedFrom (one other: Shift) (hours: Nat): Bool :=
  one.ends + hours * 60 <= other.begins || other.ends + hours * 60 <= one.begins

def Rules.keepsApart (rules: Rules) (one other: Name): Bool := (one, other) ∈ rules.apart || (other, one) ∈ rules.apart

def Rota.shiftsOf (rota: Rota) (person: Person): List Shift := rota.filter (.person == person) |> .map .shift

def Rota.peopleOn (rota: Rota) (shift: Shift): List Person := rota.filter (.shift == shift) |> .map .person

-- The days, as numbers, on which a night shift begins.
def nightsOf (shifts: List Shift): List Nat := shifts.filter .isNight |> .map (.day.index)

-- Whether more than `limit` of these days come in a row.
def tooManyInRow (limit: Nat) (days: List Nat): Bool :=
  days.any (first => (first ..= first + limit).all (day => day ∈ days))

-- The duties that fall on a day the person asked to have off.
def Rota.unmet (rota: Rota): List Duty := rota.filter (duty => duty.shift.day ∈ duty.person.wishes)

-- How unevenly the shifts are shared out: the most anybody has, less the fewest.
def Rota.spread (rota: Rota) (people: List Person): Nat :=
  let counts := people.map (person => (rota.shiftsOf person).length)
  counts.maximum.getOrElse 0 - counts.minimum.getOrElse 0

-- What a rota costs, the less the better: an unmet wish counts as much as one
-- more shift between the most anybody has and the fewest.
def Problem.cost (problem: Problem) (rota: Rota): Nat := rota.spread problem.people + rota.unmet.length
