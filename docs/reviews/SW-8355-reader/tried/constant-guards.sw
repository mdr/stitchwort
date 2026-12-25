-- Guards on a constant by a comparison, and the workarounds for finding 1.
import Std (Bool, List, Nat, Set)

def lim: Nat := 9

def small: List Nat := [1, 2, 3]

def below: Nat → Nat
  | k if k <= lim => 1
  | _ => 2

theorem belowIn ∀ (k: Nat) (h: k ≤ lim): below k = 1 := below.eq1 k h

def other: List Nat → Nat
  | xs if xs = small => 1
  | _ => 2

theorem otherIn ∀ (xs: List Nat) (h: xs = small): other xs = 1 := other.eq1 xs h

def named: Nat → Nat
  | k if there: k ∈ small => 1
  | _ => 2

theorem namedIn ∀ (k: Nat) (h: k ∈ small): named k = 1 := named.eq1 k h

def tested: Nat → Nat
  | k if small.contains k => 1
  | _ => 2

theorem testedIn ∀ (k: Nat) (h: small.contains k = True): tested k = 1 := tested.eq1 k h

def asBool: Nat → Nat
  | k if k ∈ small && True => 1
  | _ => 2

theorem asBoolIn ∀ (k: Nat) (h: (k ∈ small && True) = True): asBool k = 1 := asBool.eq1 k h

def before: Nat → Nat
  | k if k ∈ small => 1
  | _ => 2

theorem beforeCases ∀ (k: Nat): before k ≤ 2 := cases

theorem beforeMatch ∀ (k: Nat) (h: k ∈ small): before k = 1 := match k with
  | j if j ∈ small => byComputing
  | _ => cases
