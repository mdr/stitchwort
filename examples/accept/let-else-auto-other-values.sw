-- Below `let p := e else x`, and in an arm of an unnamed `match e with`, an
-- `[auto]` argument, `auto` and `byFacts` have what the line learned, though
-- the goal doesn't mention `e` (SW-8499). They get it only where the
-- definition doesn't check without. let-else-arithmetic-other-values.sw is
-- the same for `arithmetic`.
import Std (Bool, Nat, auto)

def underSix (n: Nat) [auto small: n < 6]: Nat := n

def notNine (n: Nat) [auto small: n ≠ 9]: Nat := n

theorem sixFromFive ∀ (n: Nat) (small: n < 5): n < 6 := arithmetic

-- An `[auto]` argument, and `auto` as a proof.
def viaArgument (n: Nat): Nat :=
  let True := n < 5 else 0
  underSix n

def viaNot (n: Nat): Nat :=
  let True := n < 5 else 0
  notNine n

def viaAuto (n: Nat): Nat :=
  let True := n < 5 else 0
  let small: n < 6 := auto
  underSix n

-- One side of what was tested.
def viaSide (p q: Bool) (f: p = True → Nat): Nat :=
  let True := p && q else 0
  f auto

-- Two lines, both needed; and one of three.
def viaTwo (a b: Nat): Nat :=
  let True := a < 5 else 0
  let True := b ≤ a else 0
  underSix b

def viaFirst (a b c: Nat): Nat :=
  let True := a < 5 else 0
  let True := b < 100 else 0
  let True := c < 100 else 0
  underSix a

-- `byFacts`, with a listed lemma and with a rule in scope.
def viaFact (n: Nat): Nat :=
  let True := n < 5 else 0
  let small := sixFromFive n (byFacts)
  n

def viaLemma (n: Nat): Nat :=
  let True := n < 5 else 0
  let small: n < 6 := byFacts [sixFromFive n]
  n

def viaRule (n: Nat) (fine: Nat → Prop) (rule: ∀ (k: Nat) => k < 5 → fine k) (use: fine n → Nat): Nat :=
  let True := n < 5 else 0
  use (byFacts)

-- In an arm.
def viaArm (n: Nat): Nat := match n < 5 with
  | True => underSix n
  | False => 0
