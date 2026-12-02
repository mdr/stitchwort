-- expect-error: E-TYPE-MISMATCH
-- A rule whose function argument (`getAlter`'s `f`) nothing in the rule fixes:
-- the error names the rewrite, not a `|>` that isn't in the source (SW-5505).
import Std (Eq, Map, Nat, Option)

def take (bag: Map Nat Nat) (color: Nat): Map Nat Nat :=
  bag.alter color (match some | Some count if count > 1 => count - 1)

theorem getTake ∀ (bag: Map Nat Nat) (next held: Nat)
    (found: bag.get next = Some held):
    (take bag next).get next = (if held > 1 then Some (held - 1) else None) :=
  rewrite Map.getAlter bag next, found then
    match big: held > 1 with
      | True => byComputing
      | False => byComputing
