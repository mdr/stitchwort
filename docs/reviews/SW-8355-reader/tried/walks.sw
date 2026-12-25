-- `byWalking` through conditions on a membership, and opaque functions with one.
import Std (Bool, Char, List, Nat, Option, Parse, Set)

def look(): {Parse Nat} Option Nat := Parse.next (n => True)

@[walk]
theorem givesLook: Parse.Gives Parse.Invariant.any (() => look()) ((v: Option Nat) => True) :=
  Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)

def inSet (s: Set Nat): {Parse Nat} Nat := match look() with
  | Some n => if n ∈ s then 1 else 2
  | None => 0

theorem givesSet ∀ (s: Set Nat): Parse.Gives Parse.Invariant.any (() => inSet s) (n => n <= 2) := byWalking []

def inList (s: List Nat): {Parse Nat} Nat := match look() with
  | Some n => if n ∉ s then 1 else 2
  | None => 0

theorem givesList ∀ (s: List Nat): Parse.Gives Parse.Invariant.any (() => inList s) (n => n <= 2) := byWalking []

def inRange(): {Parse Nat} Nat := match look() with
  | Some n => if n ∈ 0 ..< 9 then n else 3
  | None => 0

theorem givesRange: Parse.Gives Parse.Invariant.any (() => inRange()) (n => n <= 8) := byWalking []

def inLong(): {Parse Nat} Nat := match look() with
  | Some n => if n ∈ 0 ..< 1000 then n else 3
  | None => 0

theorem givesLong: Parse.Gives Parse.Invariant.any (() => inLong()) (n => n <= 999) := byWalking []

def inLoop (fuel count: Nat) (s: List Nat): {Parse Nat} Nat := match fuel with
  | Zero => count
  | Succ more =>
    match look() with
      | Some n => if n ∈ s && n ∉ 3 ..< 9 then inLoop more (count + 1) s else count
      | None => count

theorem givesLoop ∀ (fuel count: Nat) (s: List Nat):
    Parse.Gives Parse.Invariant.any (() => inLoop fuel count s) (n => count <= n) :=
  byWalking []

def kept (s: List Nat): {Parse Nat} Nat := match look() with
  | Some n => if n ∈ s then n else 3
  | None => 3

theorem givesKept ∀ (s: List Nat): Parse.Gives Parse.Invariant.any (() => kept s) (n => n ∈ s ∨ n = 3) :=
  byWalking [] then byFacts

theorem givesKeptTest ∀ (s: List Nat): Parse.Gives Parse.Invariant.any (() => kept s) (n => s.contains n ∨ n = 3) :=
  byWalking [] then byFacts

def guarded (s: List Nat): {Parse Nat} Nat := match look() with
  | Some n if n ∈ s => 1
  | Some n => 2
  | None => 0

theorem givesGuarded ∀ (s: List Nat): Parse.Gives Parse.Invariant.any (() => guarded s) (n => n <= 2) := byWalking []

opaque def hidden (n: Nat) (s: Set Nat): Nat := if n ∈ s then 1 else 2

theorem hiddenRuns: hidden 1 [1].toSet = 1 unfolding hidden := byComputing

theorem hiddenLe ∀ (n: Nat) (s: Set Nat): hidden n s ≤ 2 unfolding hidden := cases

theorem hiddenIn ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): hidden n s = 1 unfolding hidden := rewrite h

theorem hiddenSame ∀ (n: Nat) (s: Set Nat): hidden n s = (if s.contains n then 1 else 2) unfolding hidden := byComputing

theorem hiddenBy ∀ (n: Nat) (s: Set Nat) (h: n ∈ s): hidden n s = 1 := rewrite hidden.unfold, h

opaque def hiddenList (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2

theorem hiddenListLe ∀ (n: Nat) (s: List Nat): hiddenList n s ≤ 2 := rewrite hiddenList.unfold then cases
