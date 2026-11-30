import Std (Bool, List, Nat, Eq)

def viaEta (xs: List Nat): List Nat :=
  let small := n => n < 3
  xs.filter (x => small x)

def annotated (xs: List Nat): List Nat :=
  let small: Nat → Bool := n => n < 3
  xs.filter small

theorem same ∀ (xs: List Nat): viaEta xs = annotated xs := byComputing

theorem show ∀ (xs: List Nat) (x: Nat): 0 = 1 :=
  let small := (n: Nat) => n < 3
  let h := List.memFilter xs (y => small y)
  h

theorem showAnnotated ∀ (xs: List Nat) (x: Nat): 0 = 1 :=
  let small: Nat → Bool := n => n < 3
  let h := List.memFilter xs small
  h

-- one name used both ways: as a Bool function (by eta) and as a proposition
theorem mixed ∀ (xs: List Nat) (x: Nat) (member: x ∈ xs) (less: x < 3): 0 = 1 :=
  let small := (n: Nat) => n < 3
  let asProp: small x := less
  let kept := List.memFilterIntro xs (y => small y) member asProp
  kept

-- the Bool-annotated function used as a predicate
theorem mixedBool ∀ (xs: List Nat) (x: Nat) (member: x ∈ xs) (less: x < 3) (all: List.All (n => n < 3) xs): 0 = 1 :=
  let small: Nat → Bool := n => n < 3
  let asProp: small x := less
  let every: List.All small xs := all
  every

def viaIf (k: Nat): Nat :=
  let small := (n: Nat) => n < 3
  if small k then 1 else 0
