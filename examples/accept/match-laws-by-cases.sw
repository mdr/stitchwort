-- A `match` on a field of a record that the goal has whole, where a law of the
-- record is proved by `cases` over the test the field makes: the arms compute
-- the goal, with no `rewrite` (SW-8752; `match-generalise-record-laws.sw` has
-- the laws that say nothing of the test).
import Std (List, Nat, Option)

--| Something to write: why it is refused, what it does, and a law of the two.
type Write = {
  refused: Option Nat,
  apply: Nat → Option Nat,
  saves: ∀ (state after: Nat) => apply state = Some after → refused = None
}

def add (n: Nat): Write := {
  refused = if n < 5 then Some n else None,
  apply = state => if n < 5 then None else Some (state + n),
  saves = state after => cases
}

def nothing: Write := { refused = None, apply = Some, saves = _ _ _ => byComputing }

def Write.then (first second: Write): Write :=
  let refused := if first.refused.isSome then first.refused else second.refused
  {
    refused,
    apply = state =>
      match refused with
        | Some _ => None
        | None => (first.apply state).flatMap second.apply,
    saves = state after saved => match one: refused with | None => byComputing
  }

def Write.leaves (write: Write) (state: Nat): Nat := match write.apply state with
  | Some after => after
  | None => state

theorem refusedLeaves ∀ (n state: Nat):
    (nothing.then (add n)).leaves state = state ∨ (nothing.then (add n)).refused = None :=
  match (nothing.then (add n)).refused with
    | None => Inr byComputing
    | Some _ => Inl byComputing

theorem named ∀ (n state: Nat): (nothing.then (add n)).leaves state = state ∨ (add n).refused = None :=
  match fits: (add n).refused with
    | None => Inr fits
    | Some _ => Inl byComputing
