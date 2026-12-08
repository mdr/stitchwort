-- `literal-division` fires only where nothing fixes the type of a `/` of two
-- whole numerals. A written type, a `Nat` result or parameter and a variable
-- fix it, and a division that doesn't round loses nothing.
import Std (Int, Rat)

def writtenNat: Nat := 7 / 2

def floorSeven: Nat := (7 / 2: Nat)

def writtenRat: Rat := 7 / 2

def halved (n: Nat): Nat := n / 2

def ratio (n: Nat): Nat := 7 / n

def fixedByUse (n: Nat): Nat :=
  let half := 1 / 2
  n + half

def fixedByAnInt (n: Int): Int :=
  let half := 1 / 2
  n + half

test "even division" := 6 / 3 == 2

test "an exact fraction" := (7 / 2: Rat) == 3.5
