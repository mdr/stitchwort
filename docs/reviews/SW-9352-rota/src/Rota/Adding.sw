-- Giving out one more duty that nothing stands against keeps the rota allowed.
namespace Rota.Adding
import Rota (..)
import Rota.Plan (..)
import Rota.Proofs (..)
import Rota.Spec (..)
import Std (List, Nat)

theorem restedSym ∀ (one other: Shift) (hours: Nat) (rested: Rested one other hours): Rested other one hours :=
  match rested with
    | Inl before => Inr before
    | Inr after => Inl after

theorem keptApartSym ∀ (rules: Rules) (one other: Person)
    (apart: KeptApart rules one other):
    KeptApart rules other one :=
  match apart with
    | Inl one => Inr one
    | Inr other => Inl other

theorem shiftsOfSame ∀ (duty: Duty) (rota: Rota):
    Rota.shiftsOf [duty, ..rota] duty.person = [duty.shift, ..rota.shiftsOf duty.person] :=
  let is: duty.person = duty.person := byComputing
  let same: (duty.person == duty.person) = True := is
  rewrite same

theorem shiftsOfOther ∀ (duty: Duty) (rota: Rota) (person: Person)
    (other: duty.person ≠ person):
    Rota.shiftsOf [duty, ..rota] person = rota.shiftsOf person :=
  let no: (duty.person == person) = False := other
  rewrite no

theorem memShiftsOf ∀ (rota: Rota) (person: Person) (shift: Shift):
    shift ∈ rota.shiftsOf person ↔ (∃ (duty ∈ rota) => duty.person = person ∧ duty.shift = shift) :=
  {
    forward = member =>
      let (duty, kept, same) := List.memMapElim _ _ _ member
      let (here, who) := List.memFilterElim _ _ kept
      (duty, here, who.read, same),
    backward = (duty, here, who, same) =>
      rewrite <- same then
        List.memMapIntro _ _ (List.memFilterIntro _ (duty => duty.person == person) here who) (.shift)
  }

theorem worksNightIff ∀ (rota: Rota) (person: Person) (day: Nat):
    WorksNight rota person day ↔ day ∈ nightsOf (rota.shiftsOf person) :=
  {
    forward = (duty, here, who, night, same) =>
      let shift := (memShiftsOf rota person duty.shift).backward (duty, here, who, byComputing)
      rewrite <- same then List.memMapIntro _ _ (List.memFilterIntro _ .isNight shift night) (shift => shift.day.index),
    backward = member =>
      let (shift, kept, same) := List.memMapElim _ _ _ member
      let (own, night) := List.memFilterElim _ _ kept
      let (duty, here, who, is) := (memShiftsOf rota person shift).forward own
      (duty, here, who, (rewrite is then night), (rewrite is then same))
  }

theorem freeNight ∀ (limit: Nat) (days: List Nat)
    (few: tooManyInRow limit days = False) (first: Nat):
    ∃ (later: Nat) => later ≤ limit ∧ first + later ∉ days :=
  if here: first ∈ days then
    let gap := few.read first here
    let (day, near, free) := gap.read
    let (after, before) := List.memRangeBounds day first _ near
    let same: first + (day - first) = day := arithmetic
    (day - first, arithmetic, (rewrite same then free.read))
  else (0, byComputing, here)

-- Nothing has been given out yet.
theorem allowedNone ∀ (problem: Problem): Allowed problem [] := {
  known = duty member => cases,
  once = (),
  skilled = duty member => cases,
  present = duty member => cases,
  notTooMany = person => cases,
  rested = one member => cases,
  nights = person first => (0, byComputing, worked => cases),
  apart = one member => cases
}

theorem allowedMore ∀ (problem: Problem) (rota: Rota) (shift: Shift) (person: Person)
    (allowed: Allowed problem rota)
    (real: shift ∈ problem.shifts)
    (here: person ∈ problem.people)
    (free: Free problem.rules rota shift person):
    Allowed problem [{ shift, person }, ..rota] :=
  let same := shiftsOfSame { shift, person } rota
  {
    known = duty member =>
      match member with
        | Inl is => rewrite <- is then Both real here
        | Inr before => allowed.known duty before,
    once = Both
      (before =>
        free.new ((memShiftsOf rota person shift).backward ({ shift, person }, before, byComputing, byComputing)))
      allowed.once,
    skilled = duty member =>
      match member with
        | Inl is => rewrite <- is then free.skilled
        | Inr before => allowed.skilled duty before,
    present = duty member =>
      match member with
        | Inl is => rewrite <- is then free.present
        | Inr before => allowed.present duty before,
    notTooMany = who =>
      if is: person = who then (rewrite <- is, same then free.enough)
      else (rewrite shiftsOfOther { shift, person } rota who is then allowed.notTooMany who),
    rested = one oneIn other otherIn alike differ =>
      match oneIn, otherIn with
        | Inl is, Inl too => (differ (rewrite <- is, <- too)).impossible
        | Inl is, Inr before =>
          let own :=
            (memShiftsOf rota person other.shift).backward (other, before, (rewrite <- alike, <- is), byComputing)
          rewrite <- is then free.rested other.shift own (again => differ (rewrite again, <- is))
        | Inr before, Inl is =>
          let own := (memShiftsOf rota person one.shift).backward (one, before, (rewrite alike, <- is), byComputing)
          restedSym _ _ _ (rewrite <- is then free.rested one.shift own (again => differ (rewrite again, <- is)))
        | Inr before, Inr too => allowed.rested one before other too alike differ,
    nights = who first =>
      if is: person = who then
        let (later, near, not) := freeNight _ _ free.nights first
        let own: Rota.shiftsOf [{ shift, person }, ..rota] who = [shift, ..rota.shiftsOf person] :=
          rewrite <- is then same
        (later, near, worked => not (rewrite <- own then (worksNightIff _ _ _).forward worked))
      else
        let (later, near, not) := allowed.nights who first
        (
          later,
          near,
          worked =>
            not
              ((worksNightIff _ _ _).backward
                (rewrite <- shiftsOfOther { shift, person } rota who is then (worksNightIff _ _ _).forward worked))
        ),
    apart = one oneIn other otherIn differ overlap =>
      match oneIn, otherIn with
        | Inl is, Inl too => (differ (rewrite <- is, <- too)).impossible
        | Inl is, Inr before =>
          rewrite <- is at overlap then rewrite <- is then free.apart other before (overlap.right, overlap.left)
        | Inr before, Inl is =>
          rewrite <- is at overlap then
            rewrite <- is then apart => free.apart one before overlap (keptApartSym _ _ _ apart)
        | Inr before, Inr too => allowed.apart one before other too differ overlap
  }
