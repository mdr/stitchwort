-- expect-error: E-TYPE-MISMATCH
-- The number in `isOne` waits for the type of `e.snd`, which only the use
-- says: a `Bool`, as `isOne` is used for a proof of `c < 3`, an equation of
-- `Bool`s. So the number is a mismatch, found while the use is checked,
-- under more variables than the `let` and against a type that mentions one
-- of them (`Small c`). The error is about the `let`'s value, where they
-- aren't in scope.

import Std (Nat, Bool)

def Small (n: Nat): Prop := n < 3

def pick [n: Nat] (b: Bool) (less: n < 3): Small n := less

theorem small ∀ (k: Nat): ∀ (a b c: Nat) (less: c < 3) => Small c :=
  let isOne := e => (byComputing: e.snd = 1)
  a b c less => pick True (isOne (k, True))
