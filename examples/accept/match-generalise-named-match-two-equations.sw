-- A named `match` on two tests passes its helper two `byComputing`
-- equations in one call; a proof `match` on the same two tests takes each
-- out by its place, and replaces both in the call (SW-7020, after SW-7011).
import Std (Eq, Fail, Nat, Result)

type Sq = { side: Nat, odd: side % 2 = 1, three: side % 3 = 1 }

def mkNamed (n k: Nat): {Fail} Sq :=
  if k != 0 then Fail.fail "no"
  else
    match h: n % 2 == 1, g: n % 3 == 1 with
      | True, True => { side = n }
      | _, _ => Fail.fail "even"

theorem mkNamedSound ∀ (n k: Nat) (sq: Sq) (ok: Fail.toResult (() => mkNamed n k) = Ok sq): sq.side % 2 = 1 :=
  match z: k != 0 with
    | False =>
      match odd: n % 2 == 1, th: n % 3 == 1 with
        | True, True => rewrite (Eq.cong Sq.side (Result.okInjective ok)).flipped then odd.read
