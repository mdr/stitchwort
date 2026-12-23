-- The right side of `a || b` is checked knowing that `a` is false, and
-- the right side of `a && b` knowing that it holds, however the
-- comparison is spelt: `getLt` asks for `i < xs.length`, which follows
-- from `¬(xs.length ≤ i)` by arithmetic and isn't the fact itself.
def missingOrIs (xs: List Nat) (i x: Nat): Bool := xs.length <= i || xs.getLt i == x

def missingOrIsFlipped (xs: List Nat) (i x: Nat): Bool := i >= xs.length || xs.getLt i == x

def missingOrIsStrict (xs: List Nat) (i x: Nat): Bool := xs.length < i + 1 || xs.getLt i == x

theorem missing: missingOrIs [4, 5] 2 9 = True := byComputing
theorem found: missingOrIs [4, 5] 1 5 = True := byComputing
theorem different: missingOrIs [4, 5] 1 4 = False := byComputing
theorem flippedFound: missingOrIsFlipped [4, 5] 0 4 = True := byComputing
theorem strictDifferent: missingOrIsStrict [4, 5] 0 5 = False := byComputing

-- The same with `&&`, where the left side says more than is needed.
def presentAndIs (xs: List Nat) (i x: Nat): Bool := i + 2 <= xs.length && xs.getLt i == x

theorem present: presentAndIs [4, 5] 0 4 = True := byComputing
theorem absent: presentAndIs [4, 5] 1 5 = False := byComputing

-- As the condition of an `if` and of a guarded arm, and further along a
-- chain: each right side knows every `||` operand before it is false.
def count (xs: List Nat) (i x: Nat): Nat := if xs.length <= i || xs.getLt i == x then 1 else 0

def countArm (xs: List Nat) (i x: Nat): Nat := match i with
  | j if j >= xs.length || xs.getLt j == x => 1
  | _ => 0

def chained (xs: List Nat) (i x: Nat): Bool := xs.length <= i || x == 3 || xs.getLt i == x

theorem counted: count [4, 5] 1 5 = 1 := byComputing
theorem notCounted: count [4, 5] 1 4 = 0 := byComputing
theorem armCounted: countArm [4, 5] 7 0 = 1 := byComputing
theorem armNotCounted: countArm [4, 5] 0 5 = 0 := byComputing
theorem chainedLast: chained [4, 5] 0 4 = True := byComputing
theorem chainedNone: chained [4, 5] 0 5 = False := byComputing
