-- expect-error: E-DECREASING
-- Where the function has an error, that is the only one: nothing is said of
-- its `induct` or of its equations (SW-9445).
import Std (Nat)

def sink (n: Nat): Nat
    decreasing n
:=
  if n == 0 then 0 else sink (n - 0)

theorem sinkZero ∀ (n: Nat): sink n = 0 := match induct (sink n) with
  | eqIfTrue n h => byComputing
  | eqIfFalse n h ih => ih

theorem byEquation: sink 0 = 0 := rewrite sink.eq.ifTrue 0 byComputing

theorem byPrinciple ∀ (n: Nat): sink n = 0 := sink.induct (n result => result = 0) (n h => byComputing) (n h ih => ih) n
