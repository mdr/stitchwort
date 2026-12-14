-- expect-warning: L-REQUIRE-ENSURE
-- effectful-let-facts.md §6.5: a `let { proof = h } := Fail.require c msg`
-- whose `h` the rest never writes (an `[auto]` argument finds the fact) is
-- `Fail.ensure c msg` as a line, which gives the lines below it the same
-- fact unnamed: the lint `require-ensure` (a hint) says so, with `h` a name or
-- `_`. It stays quiet
-- where the rest writes `h`.
import Std (Fail, Nat)

def safeDiv (n d: Nat) [auto nonzero: (d != 0) = True]: Nat := n / d

def divided (n d: Nat): {Fail} Nat :=
  let { proof = _ } := Fail.require (d != 0) "zero divisor"
  safeDiv n d

-- Not firing: the rest writes `positive`.
def given (n d: Nat): {Fail} Nat :=
  let { proof = positive } := Fail.require (d != 0) "zero divisor"
  safeDiv n d [nonzero := positive]
