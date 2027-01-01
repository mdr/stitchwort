-- Each test the program makes says what its rule says: nothing stands against a
-- duty exactly when it is `Free`.
namespace Rota.Proofs
import Rota (..)
import Rota.Choose (..)
import Rota.Plan (..)
import Rota.Spec (..)
import Std (List, Nat)

-- `objections` says nothing exactly when these hold.
type Free (rules: Rules) (rota: Rota) (shift: Shift) (person: Person): Prop = {
  skilled: shift.skill ∈ person.skills,
  present: shift.day ∉ person.away,
  new: shift ∉ rota.shiftsOf person,
  enough: (rota.shiftsOf person).length < rules.shiftsEach,
  rested: ∀ (other ∈ rota.shiftsOf person) => other ≠ shift → Rested shift other rules.restHours,
  nights: tooManyInRow rules.nightsInRow (nightsOf [shift, ..rota.shiftsOf person]) = False,
  apart: ∀ (duty ∈ rota) => Overlap duty.shift shift → ¬KeptApart rules person duty.person
}

theorem emptyParts ∀ (xs ys: List a): (xs ++ ys).isEmpty ↔ xs.isEmpty ∧ ys.isEmpty := cases

theorem guardEmpty ∀ (c: Bool) (x: a): (if c then [x] else []).isEmpty ↔ c = False := cases c

theorem notFalse ∀ [c: Bool] (yes: c = True): (!c) = False := rewrite yes

theorem notTrue ∀ [c: Bool] (no: ¬(c = True)): c = False := match c with
  | True => (no byComputing).impossible
  | False => byComputing

theorem guardsNone ∀ (c d: Bool) (x: a):
    (if c then if d then Some x else None else None) = None ↔ (c = True → d = False) :=
  cases c, d

theorem filterMapEmpty ∀ (f: a → Option b) (xs: List a): (xs.filterMap f).isEmpty ↔ (∀ (x ∈ xs) => f x = None) :=
  match xs with
    | [] => cases
    | [x, ..rest] =>
      let ih := filterMapEmpty f rest
      match found: f x with
        | Some y => {
          forward = no => cases,
          backward = all =>
            let nothing: Some y = None := rewrite <- found then all x (Inl byComputing)
            cases
        }
        | None => {
          forward = no =>
            y member =>
              match member with
                | Inl same => rewrite <- same then found
                | Inr later => ih.forward no y later,
          backward = all => ih.backward (y later => all y (Inr later))
        }

theorem restedIff ∀ (one other: Shift) (hours: Nat): one.restedFrom other hours ↔ Rested one other hours :=
  { forward = yes => yes.read, backward = rested => rested }

theorem overlapIff ∀ (one other: Shift): one.overlaps other ↔ Overlap one other :=
  { forward = yes => yes.read, backward = (a, b) => Both a b }

theorem apartIff ∀ (rules: Rules) (one other: Person):
    rules.keepsApart one.name other.name ↔ KeptApart rules one other :=
  {
    forward = yes =>
      match yes.read with
        | Inl one => Inl one.read
        | Inr other => Inr other.read,
    backward = match
      | Inl one => Inl one
      | Inr other => Inr other
  }

theorem free ∀ (rules: Rules) (rota: Rota) (shift: Shift) (person: Person):
    (rules.objections rota shift person).isEmpty ↔ Free rules rota shift person :=
  {
    forward = none =>
      let (a, b) := (emptyParts _ _).forward none
      let (c, d) := (emptyParts _ _).forward b
      let (e, f) := (emptyParts _ _).forward d
      let (g, h) := (emptyParts _ _).forward f
      let (i, j) := (emptyParts _ _).forward h
      let (k, l) := (emptyParts _ _).forward j
      {
        skilled = ((guardEmpty _ _).forward a).read,
        present = ((guardEmpty _ _).forward c).read,
        new = ((guardEmpty _ _).forward e).read,
        enough = ((guardEmpty _ _).forward g).read,
        rested = other member different =>
          let fine := (guardsNone _ _ _).forward ((filterMapEmpty _ _).forward i other member) different
          (restedIff shift other rules.restHours).forward fine.read,
        nights = (guardEmpty _ _).forward k,
        apart = duty member overlap =>
          apart =>
            let fine :=
              (guardsNone _ _ _).forward
                ((filterMapEmpty _ _).forward l duty member)
                ((overlapIff _ _).backward overlap)
            let apart: rules.keepsApart person.name duty.person.name = True := (apartIff _ _ _).backward apart
            rewrite apart at fine then cases
      },
    backward = free =>
      let close :=
        (filterMapEmpty
          (other =>
            if other != shift then if !(shift.restedFrom other rules.restHours) then Some (TooClose other) else None
            else None)
          (rota.shiftsOf person)).backward
          (other member =>
            (guardsNone _ _ _).backward (different =>
              notFalse ((restedIff shift other rules.restHours).backward (free.rested other member different.read))))
      let together :=
        (filterMapEmpty
          (duty =>
            if duty.shift.overlaps shift then
              if rules.keepsApart person.name duty.person.name then Some (NotWith duty.person.name) else None
            else None)
          rota).backward
          (duty member =>
            (guardsNone _ _ _).backward (overlap =>
              notTrue (apart =>
                free.apart duty member
                  ((overlapIff duty.shift shift).forward overlap)
                  ((apartIff rules person duty.person).forward apart))))
      (emptyParts _ _).backward
        (Both
          ((guardEmpty _ _).backward (notFalse free.skilled))
          ((emptyParts _ _).backward
            (Both
              ((guardEmpty _ _).backward (notTrue (away => free.present away.read)))
              ((emptyParts _ _).backward
                (Both
                  ((guardEmpty _ _).backward (notTrue (on => free.new on.read)))
                  ((emptyParts _ _).backward
                    (Both
                      ((guardEmpty _ _).backward (notTrue (full => arithmetic)))
                      ((emptyParts _ _).backward
                        (Both close
                          ((emptyParts _ _).backward (Both ((guardEmpty _ _).backward free.nights) together)))))))))))
  }
