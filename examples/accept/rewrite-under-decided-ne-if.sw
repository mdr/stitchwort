-- A `rewrite` in a proof `match`'s arm, where the goal holds a decided
-- `!=` `if` whose test the rules change: the first rule (`Nat.zeroAdd m`,
-- `Nat.sqrtMul side`) rewrites inside the decision, the second
-- (`DecEq.trueOfNe big`, `DecEq.neSelf …`) rewrites its test. The proof the
-- `if`'s helper is passed for its equation (`d.holds = t`, a variable once
-- the `match` takes it out) is carried along each rule with the decision,
-- and a proof that mentions a lambda's variable inside the goal (the `h` of
-- the decision's `sound = h => …`) is left as it is (SW-7018).
import Std (Bool, DecEq, Fail, Nat, Result, Void)

type Sq = { side: Nat, odd: side % 2 = 1 }

def mk (n: Nat): {Fail} Sq :=
  if n != 1 then (if n % 2 == 1 then { side = n } else Fail.fail "even") else Fail.fail "one"

theorem mkOk ∀ (m: Nat)
    (odd: m % 2 = 1)
    (big: m ≠ 1):
    ∃ (sq: Sq) => Fail.toResult (() => mk (0 + m)) = Ok sq ∧ sq.side = m :=
  match isOdd: (0 + m) % 2 == 1 with
    | True => rewrite Nat.zeroAdd m, DecEq.trueOfNe big then Witness _ (Both byComputing byComputing)
    | False => Void.impossible (DecEq.soundFalse _ _ (rewrite Nat.zeroAdd m at isOdd then isOdd) odd)

def get (count: Nat): {Fail} Sq :=
  let side := count.sqrt
  if side * side != count then Fail.fail "not a square"
  else if side % 2 == 1 then { side }
  else Fail.fail "even"

theorem getOk ∀ (side: Nat)
    (odd: side % 2 = 1):
    ∃ (sq: Sq) => Fail.toResult (() => get (side * side)) = Ok sq ∧ sq.side = side :=
  match isOdd: (side * side).sqrt % 2 == 1 with
    | True => rewrite Nat.sqrtMul side, DecEq.neSelf (side * side) then Witness _ (Both byComputing byComputing)
    | False => Void.impossible (DecEq.soundFalse _ _ (rewrite Nat.sqrtMul side at isOdd then isOdd) odd)
