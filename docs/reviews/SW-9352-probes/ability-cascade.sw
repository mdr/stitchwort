-- `Empty` needs an import. That one mistake inside the ability is reported, and
-- then `Choose` is no ability at every use.
import Std (List)

ability Choose where
  pick: List Nat → {Choose} Nat
  giveUp: () → {Choose} Empty

def one(): {Choose} Nat := Choose.pick [1, 2]
def two(): {Choose} Nat := one() + 1
def three(): {Choose} Nat := two() + 1
