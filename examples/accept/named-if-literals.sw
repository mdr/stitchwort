-- The proof of a condition written with literals alone says what it proves
-- where it is used: `h: 1200 ≤ 30000` tells `within` its `most`, whose own
-- `[auto]` proof is then found (SW-7790).
import Std (Nat, Int, Bool, Option, SafeNat, Fail)

def within [most: Nat] (n: Nat) (bounded: n ≤ most) [auto small: most ≤ 100000]: Nat := most - n

def ofLiterals: Nat := if h: 1200 ≤ 30000 then within 1200 h else 0

def ofLocal: Nat :=
  let grams := 1200
  if h: grams ≤ 30000 then within grams h else 0

def ofParameter (grams: Nat): Nat := if h: grams ≤ 30000 then within grams h else 0

def ofAnnotated: Nat := within 1200 (arithmetic: 1200 ≤ 30000)

def ofLet: Nat :=
  let light: 1200 ≤ 30000 := arithmetic
  within 1200 light

-- The same where the block performs something.
def ofPerformed (weigh: Nat → {Fail} Nat): {Fail} Nat :=
  let grams := 1200
  let more := weigh 3
  if h: grams ≤ 30000 then within grams h + more else weigh 0

-- Where a use says what the literals are, they are that.
def ofInt (bounded: (3: Int) ≤ 5): Nat := 1

def laterInt: Nat := if h: 3 ≤ 5 then ofInt h else 0

-- The type of `n` isn't known until after the condition.
def ofLater: Option Nat := (Some 3).map (n => if h: n ≤ 5 then within n h else 0)

test "a bound in a test's body" :=
  let grams := 1200
  if light: grams ≤ 30000 then (SafeNat.ofBounded grams light).value == 1200 else False

test "the bound found is the one written" := ofLiterals == 28800 && ofLocal == 28800 && ofAnnotated == 28800
