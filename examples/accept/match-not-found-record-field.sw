-- expect-warning: W-MATCH-NOT-FOUND
-- A record hypothesis shows only its parameters: what its fields state is
-- in no type a `match` reads, so `half x` isn't found though `held.none`
-- is about it (SW-8035). The warning names the field and says to bind it
-- with a `let` first, for a hypothesis in scope and for one still to be
-- introduced. accept/match-found-record-field-let.sw does so.
namespace Probe
import Std (Nat, Option)

def double (n: Nat): Nat := n + n

def half (n: Nat): Option Nat := if n % 2 == 0 then Some (n / 2) else None

type Holds (x: Nat) = { none: half x = None }

theorem inScope ∀ (x: Nat) (held: Holds x): double x = x + x := match h: half x with
  | None => byComputing
  | Some k => byComputing

theorem toIntroduce ∀ (x: Nat): Holds x → double x = x + x := match h: half x with
  | None => held => byComputing
  | Some k => held => byComputing
