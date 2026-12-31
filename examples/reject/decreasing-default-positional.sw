-- expect-error: E-DEFAULT-POSITIONAL
-- A `decreasing` function's own call follows the rule of every other call: a
-- parameter with a default is given by its name.

def stepsDown (n: Nat) (step: Nat := 1): Nat
    decreasing n
:=
  if small: n < 5 then step else stepsDown (n - 5) step
