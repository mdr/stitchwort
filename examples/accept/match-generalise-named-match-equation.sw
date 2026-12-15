-- A proof `match` on a test that a named `match` in the program decides
-- (here the retry of a plain `if`, `match %if: n % 2 == 1 with`): the
-- program's helper is passed `byComputing` for its equation, `test = test`,
-- and generalising the test leaves it at a place that now wants
-- `test = s`. That `byComputing` is taken out as a variable, by its place;
-- the outer `if k != 0`'s `byComputing`, which proves something else, is
-- taken out on its own (SW-7011).
import Std (Eq, Fail, Nat, Result)

type Sq = { side: Nat, odd: side % 2 = 1 }

def mk (n k: Nat): {Fail} Sq :=
  if k != 0 then Fail.fail "no"
  else if n % 2 == 1 then { side = n }
  else Fail.fail "even"

theorem mkSound ∀ (n k: Nat) (sq: Sq) (ok: Fail.toResult (() => mk n k) = Ok sq): sq.side % 2 = 1 :=
  match z: k != 0 with
    | False =>
      match odd: n % 2 == 1 with
        | True => rewrite (Eq.cong Sq.side (Result.okInjective ok)).flipped then odd.read

-- A `rewrite` reaching inside the omitted field's proof, once the `match`
-- has opened the helper.
theorem mkSide ∀ (m k: Nat) (sq: Sq) (ok: Fail.toResult (() => mk (m + 0) k) = Ok sq): sq.side = m :=
  match z: k != 0 with
    | False =>
      match odd: (m + 0) % 2 == 1 with
        | True => rewrite Nat.addZero m at ok then (Eq.cong Sq.side (Result.okInjective ok)).flipped

-- The same with the named `match` written in the program.
def mkNamed (n k: Nat): {Fail} Sq :=
  if k != 0 then Fail.fail "no"
  else
    match h: n % 2 == 1 with
      | True => { side = n }
      | False => Fail.fail "even"

theorem mkNamedSound ∀ (n k: Nat) (sq: Sq) (ok: Fail.toResult (() => mkNamed n k) = Ok sq): sq.side % 2 = 1 :=
  match z: k != 0 with
    | False =>
      match odd: n % 2 == 1 with
        | True => rewrite (Eq.cong Sq.side (Result.okInjective ok)).flipped then odd.read
