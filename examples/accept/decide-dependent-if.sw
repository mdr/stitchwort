-- A proposition that is a dependent `if`, whose branches use the
-- condition's proof, is decided too (`Decidable.dite`): from the
-- condition's decision and each branch's, decided under the proof.
def A (n: Nat) (h: 3 < n): Nat := n - 3
def B (n: Nat) (h: ¬(3 < n)): Nat := n

def P (n: Nat): Prop := if h: 3 < n then A n h = 1 else B n h = 1

def t (n: Nat): Bool := P n

theorem tAtFour: t 4 = True := byComputing
theorem tAtThree: t 3 = False := byComputing
theorem tAtFive: t 5 = False := byComputing
theorem tAtOne: t 1 = True := byComputing

-- As a test in a lambda.
def kept (xs: List Nat): List Nat := xs.filter (n => if h: 3 < n then A n h = 1 else B n h = 1)

theorem keptSome: kept [0, 1, 2, 3, 4, 5] = [1, 4] := byComputing

-- In a conjunction, as a part decided on its own.
def both (n: Nat): Bool := P n ∧ n = 1

theorem bothAtOne: both 1 = True := byComputing

-- An unnamed condition whose proof a branch needs (`getLt` asks for
-- `i < xs.length`) is a dependent `if` too.
def ZeroAt (xs: List Nat) (i: Nat): Prop := if i < xs.length then xs.getLt i = 0 else False

def zeroAt (xs: List Nat) (i: Nat): Bool := ZeroAt xs i

theorem zeroAtOne: zeroAt [1, 0] 1 = True := byComputing
theorem zeroAtPast: zeroAt [1, 0] 2 = False := byComputing
