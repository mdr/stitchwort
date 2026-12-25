-- Below `let p := e else x`, and in an arm of an unnamed `match e with`,
-- `arithmetic` has what the line learned about a number, or from a test of
-- numbers, though the goal is about other values and only another fact
-- joins the two (SW-8445).
import Std (Bool, Int, List, Nat, Option, Void, auto)

def upTo10 (n: Nat) (low: n ≤ 10): Nat := n

-- A comparison that is `True`, and one that is `False`.
def viaTrue (n: Nat): Nat :=
  let True := n < 5 else 0
  upTo10 n arithmetic

def viaFalse (n: Nat): Nat :=
  let False := 5 ≤ n else 0
  upTo10 n arithmetic

-- Two tests in one, and an `==`.
def viaBoth (n: Nat): Nat :=
  let True := n < 5 && 2 ≤ n else 0
  upTo10 n arithmetic

def viaEqual (n m: Nat) (h: n ≤ m): Nat :=
  let True := m == 7 else 0
  upTo10 n arithmetic

-- Two lines, both needed.
def viaTwo (a b: Nat): Nat :=
  let True := a < 5 else 0
  let True := b ≤ a else 0
  upTo10 b arithmetic

-- With a listed fact, itself from a `let … else`.
def viaListed (f: Nat → Option Nat) (n: Nat) (g: ∀ (m: Nat) => f n = Some m → n ≤ m): Nat :=
  let Some m := f n else 0
  let True := m < 5 else 0
  upTo10 n (arithmetic [g m auto])

-- On `Int`.
def viaInt (i: Int) (g: Int → Int) (h: ∀ (k: Int) => k ≤ g k): Bool :=
  let True := g i < 5 else False
  let ok: i ≤ 10 := arithmetic [h i]
  True

-- In an arm, and where `cases` is left with arithmetic.
def viaArm (n: Nat): Nat := match n < 5 with
  | True => upTo10 n arithmetic
  | False => 0

def either (n: Nat) (b: Bool) (h: (if b then n else 0) ≤ 10): Nat := n

def viaCases (n: Nat) (b: Bool): Nat :=
  let True := n < 5 else 0
  either n b (cases b)

-- In a proof.
theorem small ∀ (n: Nat) (big: 10 < n): (n < 5) = False :=
  let True := n < 5 else byComputing
  Void.impossible arithmetic
