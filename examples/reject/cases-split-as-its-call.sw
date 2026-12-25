-- expect-error: E-CASES
-- `cases` splits on what a call computes to, the head of a filtered list. The
-- path to the case shows it as the call that `label` makes (SW-8372).
import Std (Bool, List, Nat, Option)

type Reading = { means: Bool → List Nat → Option Nat }

def firstOf (wanted: Nat): Reading := {
  means = newest desk =>
    let found := desk.filter (n => n == wanted)
    if newest then found.reverse.head else found.head
}

def label (desk: List Nat) (newest: Bool) (wanted: Nat): Nat := match (firstOf wanted).means newest desk with
  | None => 0
  | Some n => if n == 3 then 0 else 1

theorem labelIsZero ∀ (desk: List Nat) (newest: Bool) (wanted: Nat): label desk newest wanted = 0 := cases
