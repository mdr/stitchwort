-- Pairs with accept/match-not-found-record-field.sw: the field bound with a
-- `let` first, as its warning says, so the `match` finds `half x` in
-- `none` and refines it (SW-8035). The `Some` arm then has `none: Some k =
-- None`, which can't hold, and needs no proof.
namespace Probe
import Std (Nat, Option)

def double (n: Nat): Nat := n + n

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

type Holds (x: Nat) = { none: half x = None }

theorem inScope ∀ (x: Nat) (held: Holds x): double x = x + x :=
  let none := held.none
  match h: half x with | None => byComputing

theorem toIntroduce ∀ (x: Nat): Holds x → double x = x + x := held =>
  let none := held.none
  match h: half x with | None => byComputing
