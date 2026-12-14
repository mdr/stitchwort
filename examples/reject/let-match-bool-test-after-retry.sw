-- expect-error: E-TYPE-MISMATCH
-- A `let` of a `match` on a pair with an arm nothing decides. The first
-- attempt at the body fails on that arm; the next has the `match` admitted
-- early as a helper, which isn't decided arm by arm, so the error comes from
-- there with SW-6919's note, not one naming an arm (SW-6921).
def probe: Option (Nat, Nat) :=
  let f := match | (a, b) => ∃ (k: Nat) => a = b + k
  [(1, 2)].find f
