-- expect-error: E-UNKNOWN-FIELD
-- What is right behind a wrong condition isn't blamed, also where it is right only for what the condition says: each definition has one error, at its condition (SW-8920).
import Std (Fail, List, Nat, auto)

ability Ask where
  ask: () → {Ask} Nat

def small (n: Nat) [auto below: n < 5]: Nat := n

def askTwice (n: Nat): {Ask} Nat := Ask.ask () + Ask.ask () + n

def askOnce (n: Nat): {Ask} Nat := Ask.ask () + n

-- The proof that `small` wants is the condition's to give.
def bySearch (n: Nat): Nat := if n < 5 && n.nope then small n else 2

def byCases (n: Nat): Nat := if n < 5 && n.nope then (let p: n < 9 := cases; n) else 0

def byName (n: Nat): Nat := if h: n < 5 && n.nope then small n [below := h.left] else 2

theorem inProof ∀ (n: Nat): n < 5 → n < 6 := below => if n.nope then arithmetic else arithmetic

theorem inGuards ∀ (n: Nat):
    (match n with
      | 0 => 1
      | _ => 1)
      = 1 :=
  match n with
    | k if k.nope => byComputing
    | 0 => byComputing
    | Succ _ => byComputing

-- Nothing says what the list holds before the second branch does.
def openType (n: Nat): Nat :=
  let ones := if n.nope then [] else [1]
  ones.length

-- What an `if` line's branch has to be depends on how the line is read.
def line (n: Nat): {Fail} Nat :=
  if n.nope then Fail.fail "no"
  n + 1

-- The computed call would run, were the condition right.
def toRun (quiet: Bool) (n: Nat): {Ask} Nat :=
  if n + 1 then 1
  else
    match (if quiet then askOnce else askTwice) n with
      | 0 => 1
      | _ => 2
