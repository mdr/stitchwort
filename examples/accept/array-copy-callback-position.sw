-- expect-warning: W-ARRAY-COPY
-- A function can hand its callback the caller's array inside something
-- it builds: `f (Some a)` or `f { inner = duo, tag = 0 }`. A change the
-- callback makes to the array there changes the caller's array, so a
-- caller reading it again pays the copy: the push costs `size + 1`, not
-- 1. A change to a part the function built itself is in place
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat, Option)

def hundred: Array Nat := Array.replicate (count := 100) 0

def handSome (a: Array Nat) (f: Option (Array Nat) → Nat): Nat := f (Some a)

def pushOpt (o: Option (Array Nat)): Nat := match o with
  | Some b => (b.push 1).size
  | None => 0

def growHanded (array: Array Nat): Nat := handSome array pushOpt

def keepHanded (array: Array Nat): Nat := growHanded array + array.size

theorem keepHandedCopies: keepHanded.time hundred = 109 := byComputing

type Duo = { left: Array Nat, right: Array Nat }

type Boxed = { inner: Duo, tag: Nat }

def boxed (duo: Duo) (f: Boxed → Array Nat): Array Nat := f { inner = duo, tag = 0 }

def growBoxed (array: Array Nat): Nat :=
  ((boxed { left = Array.replicate 3 0, right = array } .inner.right).push 1).size

def keepBoxed (array: Array Nat): Nat := growBoxed array + array.size

theorem keepBoxedCopies: keepBoxed.time hundred = 114 := byComputing

def growBoxedLeft (array: Array Nat): Nat :=
  ((boxed { left = Array.replicate 3 0, right = array } .inner.left).push 1).size

def keepBoxedLeft (array: Array Nat): Nat := growBoxedLeft array + array.size

theorem keepBoxedLeftInPlace: keepBoxedLeft.time hundred = 13 := byComputing
