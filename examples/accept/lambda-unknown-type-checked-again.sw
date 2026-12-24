-- A lambda whose parameter's type nothing has said yet, inside an argument
-- that is checked again once the call's expected type is known (SW-7992).
-- `tag`'s result type mentions its argument `n`, so the expected type is
-- compared only after the arguments, and `same (x => x + 1)` alone says
-- `Nat → Nat`, which isn't `Nat → {Fail} Nat`. So the lambda waits for the
-- expected type rather than being inferred from its body.

import Std (Bool, Fail, List, Nat, Option)

type Tag (t: Type) (n: Nat) = | MkTag (value: t)

def tag (x: a) (n: Nat): Tag a n := MkTag x

type Builder (f: Type) = { made: f, count: Nat }

def Builder.of (make: f): Builder f := { made = make, count = 0 }

def same (x: a): a := x

def throughCall: Tag (Nat → {Fail} Nat) 3 := tag (same (x => x + 1)) 3

def inBuilder: Tag (Builder (Nat → {Fail} Nat)) 3 := tag (Builder.of (x => x + 1)) 3

def twoCallsDeep: Tag (Nat → {Fail} Nat) 3 := tag (same (same (x => x + 1))) 3

def inConstructor: Tag (Option (Nat → {Fail} Nat)) 3 := tag (Some (same (x => x + 1))) 3

def inList: Tag (List (Nat → {Fail} Nat)) 3 := tag [same (x => x + 1)] 3

def inPair: Tag (Nat → {Fail} Nat, Nat) 3 := tag (same (x => x + 1), 2) 3

def inArms (first: Bool): Tag (Nat → {Fail} Nat) 3 := tag (if first then same (x => x + 1) else same (x => x)) 3

def twoParameters: Tag (Nat → Nat → {Fail} Nat) 3 := tag (same (x y => x + y)) 3

def nested: Tag (Tag (Nat → {Fail} Nat) 2) 3 := tag (tag (same (x => x + 1)) 2) 3

def inLambda: Tag (Nat → Tag (Nat → {Fail} Nat) 2) 3 := tag (same (x => tag (same (y => y + x)) 2)) 3
