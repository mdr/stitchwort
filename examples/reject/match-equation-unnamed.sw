-- expect-error: E-REFL
-- The note about the equation of a `match` that has no name says to name it,
-- rather than call it by the compiler's own (SW-8772).
import Std (List, Nat, Option)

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

def Write.leaves (write: Write) (state: Nat): Nat := match write.refused with
  | Some _ => state
  | None => (write.apply state).getOr state

theorem refusedLeaves ∀ (n state: Nat): (add n).leaves state = state + 1 ∨ (add n).refused = None :=
  match (add n).refused with
    | None => Inr byComputing
    | Some why => Inl byComputing
