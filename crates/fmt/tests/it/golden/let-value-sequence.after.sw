import Std (Nat)

def plain (p: Nat): Nat :=
  let x :=
    1; 2
  x + p

def typed (p: Nat): Nat :=
  let x: Nat :=
    1; 2
  x + p

def unit (p: Nat): Nat :=
  let () :=
    (); ()
  p

def tuple (p: Nat): Nat :=
  let (a, b) :=
    (1, 2); (3, 4)
  a + p

def bracketed (p: Nat): Nat :=
  let x := (1; 2)
  x + p
