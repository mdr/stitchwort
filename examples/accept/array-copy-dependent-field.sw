-- expect-warning: W-ARRAY-COPY
-- A data type whose field's type is an earlier field (`v: t`) may hold an
-- array, so a call returning it is a hold: the change after it copies
-- (docs/codes/W-ARRAY-COPY.md). Same for the indexed form `Any t`.
import Std (Array, Nat)

type Box: Type 1 = | MkBox (t: Type) (v: t)

type Any: Type → Type 1 = | MkAny (t: Type) (v: t): Any t

type Out: Type 1 = { arr: Array Nat, box: Box }

type OutAny: Type 1 = { arr: Array Nat, box: Any (Array Nat) }

def wrap (a: Array Nat): Box := MkBox (Array Nat) a

def wrapAny (a: Array Nat): Any (Array Nat) := MkAny (Array Nat) a

def step (a: Array Nat): Out := (let b := wrap a; { arr = a.set 0 5, box = b })

def stepAny (a: Array Nat): OutAny := (let b := wrapAny a; { arr = a.set 0 5, box = b })
