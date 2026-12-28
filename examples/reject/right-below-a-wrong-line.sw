-- expect-error: E-UNKNOWN-FIELD
-- What is right below a wrong line isn't blamed, also where it is right only for what the line should have said: each definition has one error, on its first line, and none has a hint that the line's name isn't used (SW-8932).
import Std (Fail, List, Nat, Text, auto)

ability Ask where
  ask: () → {Ask} Nat

def askTwice (n: Nat): {Ask} Nat := Ask.ask () + Ask.ask () + n

def small (n: Nat) [auto below: n < 5]: Nat := n

-- The proofs are about the value.
def ofTheValue (n: Nat): Nat :=
  let three: Nat := n.nope
  let same: three = 3 := byComputing
  let below: three < 5 := auto
  small three + small three [below := below]

-- Nothing says what type `item` has.
def ofItsType (n: Nat): Nat :=
  let item := n.nope
  let size := item.size
  if item.isRed then size 2 else n

def notUsed (n: Nat): Nat :=
  let item := n.nope
  n

def Steps: Type := List Nat

def Steps.count (steps: Steps): Nat := steps.length

def makeSteps (n: Nat): Steps := [n]

-- `count` is a method of `Steps`, not of the list that it is.
def ofItsOwnType (n: Nat): Nat :=
  let steps := makeSteps n.nope
  steps.count

-- The computed calls would run, were the first line right.
def toRun (quiet: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  let start := n.nope
  let more := f ((if quiet then askTwice else askTwice) n)
  match (if quiet then askTwice else askTwice) more with
    | 0 => 1
    | k if k < 3 => k
    | _ => more

-- What the second line knows is what the first says.
def ifLine (n: Nat): {Fail} Nat :=
  if h: n.nope then Fail.fail "no"
  let not: ¬ (n < 3) := h
  n + 1

theorem inProof ∀ (n: Nat): n < 5 → n < 6 := below =>
  let near: n < 9 := below.nope
  let far: n < 20 := arithmetic
  arithmetic
