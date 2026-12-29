-- expect-error: E-UNKNOWN-FIELD
-- What is right behind a wrong value that a `let` or a `match` takes apart isn't blamed, also where it is right only for what the value should have been: each definition has one error, at that value (SW-8949, SW-8950).
import Std (Fail, List, Nat, Text, auto)

ability Ask where
  ask: () → {Ask} Nat

def small (n: Nat) [auto below: n < 5]: Nat := n

def ofItsParts (n: Nat): Nat :=
  let (a, b) := n.nope
  let size := a.size + b
  let same: b = 3 := byComputing
  if a.isRed then size 2 else small b

-- `b` in the value is the parameter, not the name that the line gives.
def namesSwapped (a: List Nat) (b: Nat): Nat :=
  let (b, a, c) := (a, b, a.nope)
  b.length + a + c

-- What `take` gives isn't what was meant: `xs.length` would be right.
def notWhatItCalls (xs: List Nat): Nat :=
  let (few, all) := (xs.take "a", xs)
  match xs.take few with
    | k if k < 3 => k + few + all.length
    | _ => 0

def anotherFunction (xs: List Nat): Nat := match xs.take "a" with
  | k if k < 3 => k + 1
  | _ => 0

def notUsed (n: Nat): Nat :=
  let (a, b) := n.nope
  n

-- The arms are right for a `n` that is 0, and for one that isn't.
type Bits: Nat → Type =
  | NoBits: Bits 0
  | More (first: Bool) (rest: Bits n): Bits (Succ n)

def refined (n: Nat): Bits n := match n.nope with
  | 0 => NoBits
  | Succ k => More True (refined k)

-- An arm may give `a` its type.
type Typed: Type → Type 1 =
  | Number (value: Nat): Typed Nat
  | Word (value: Text): Typed Text

def valueOf (typed: Typed a): a := match typed.nope with
  | Number n => 3
  | Word text => "three"

def arms (n: Nat): Nat :=
  let item := n.nope
  match item with
    | Some k => k.half
    | None => n

-- The arms agree on a type that nothing around them says.
def between (n: Nat): Nat :=
  let shown := match n.nope with
    | 0 => "none"
    | k => k.toText
  shown.length

def performing (n: Nat): {Ask} Nat :=
  let (a, b) := (Ask.ask (), n.nope)
  match b with
    | 0 => Ask.ask () + a
    | k => small a + k

theorem inProof ∀ (n: Nat): n < 5 → n < 6 := below =>
  match n.nope with
    | 0 => byComputing
    | k => arithmetic
