namespace Aoc.Year2026.Day04.Proofs
import Aoc.Year2026.Day04 (..)
import Std (Bool, DecEq, Eq, Finite)

def Requirement.allows: Requirement → Color → Bool
  | AnyColor, _ => True
  | Exactly color, painted => color == painted
  | Clash, _ => False

def Requirement.someAllowed: Requirement → Color
  | Exactly color => color
  | _ => Red

theorem Requirement.mergeAllows ∀ (first second: Requirement) (painted: Color):
    (first.merge second).allows painted = (first.allows painted && second.allows painted) :=
  DecEq.sound
    (Finite.check
      (((first, second, painted)) =>
        (first.merge second).allows painted == (first.allows painted && second.allows painted))
      byComputing
      (first, second, painted))

theorem Requirement.allowsSomeAllowed ∀ (requirement: Requirement)
    (possible: requirement ≠ Clash):
    requirement.allows requirement.someAllowed = True :=
  match requirement with
    | AnyColor => byComputing
    | Exactly color => DecEq.refl color
    | Clash => (possible byComputing).impossible

theorem Stripe.requirementAllows ∀ (stripe: Stripe) (painted: Color):
    stripe.requirement.allows painted = True ↔ (stripe = Seen painted ∨ stripe = Unreadable) :=
  match stripe with
    | Seen color => {
      forward = same => Inl (Eq.cong Seen (DecEq.sound same)),
      backward = match
        | Inl same => cases then DecEq.refl painted
        | Inr unreadable => cases
    }
    | Unreadable => { forward = _ => Inr byComputing, backward = _ => byComputing }
