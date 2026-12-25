-- expect-error: E-TYPE-MISMATCH
-- A field, a constructor's argument or a `let` with a type's name hides the
-- type from what comes after it: the errors say which of the two the name is.
import Std (List, Nat, Option)

type Again (again: Type) = { again: Option again, other: Option again }

type Tree (a: Type) = | Leaf | Node (a: Nat) (value: a)

type Holder (f: Type → Type) = { f: Nat, held: f Nat }

def count (a: Type) (x: a): Nat :=
  let a: Nat := 3
  let all: List a := [x]
  a

--| A function type's own binder is not a field.
type Reader (a: Type) = { read: (a: Nat) → Option a }

--| Nothing is hidden here: `n` was never a type.
def plain (n: Nat) (x: n): Nat := n
