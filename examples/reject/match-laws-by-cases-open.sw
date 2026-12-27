-- expect-error: E-REFL
-- An arm that is wrong is told as the first check found it, not as the second
-- try, with the record's laws taken out, left it (SW-8752).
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
  match fits: (add n).refused with
    | None => Inr byComputing
    | Some why => Inl byComputing
