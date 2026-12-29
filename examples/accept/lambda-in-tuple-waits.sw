-- A lambda in a tuple that is given to a call, or to the left of `++`, is
-- checked against the type expected of the whole where the type it says itself
-- isn't that: `x => x + 1` may stand for a function that can fail (SW-9006).
import Std (Fail, List, Nat, Option)

type Tag (a: Type) (n: Nat) = | MkTag (value: a)

def tag (value: a) (n: Nat): Tag a n := MkTag value

def both (value: a) (use: a → b): b := use value

def first: Tag (Nat → {Fail} Nat, Nat) 3 := tag (x => x + 1, 2) 3

def last: Tag (Nat, Nat → {Fail} Nat) 3 := tag (2, x => x + 1) 3

def inOption: Tag (Option (Nat → {Fail} Nat), Nat) 3 := tag (Some (x => x + 1), 2) 3

-- Here only the lambda says what its type is.
def itself: Nat := both (x => x + 1, 2) (p => p.fst p.snd)

theorem itselfThree: itself = 3 := byComputing

def joined: List (Option (Nat → {Fail} Nat)) := [Some (x => x + 1)] ++ [None]

def chain: List (Nat → {Fail} Nat) := [x => x + 1] ++ [x => x + 2] ++ [x => x + 3]

def beforeGiven (fs: List (Nat → {Fail} Nat)): List (Nat → {Fail} Nat) := [x => x + 1] ++ fs
