-- expect-error: E-TYPE-MISMATCH
-- (b) `++` where the left side is a new type around `Bytes`, an abstract
-- type, a `Bytes` joined to a list or a text, and an unknown never settled.
import Std (Bytes, Byte, Nat)

type Wrapped = { bytes: Bytes }

def wrapped (a b: Wrapped): Wrapped := a ++ b

def abstract [t: Type] (a b: t): t := a ++ b

def mixedList (a: Bytes) (b: List Byte): Bytes := a ++ b

def mixedText (a: Bytes) (b: Text): Bytes := a ++ b

def listThenBytes (a: List Byte) (b: Bytes): List Byte := a ++ b

def unknown (n: Nat): Nat :=
  let join := a b => a ++ b
  n
