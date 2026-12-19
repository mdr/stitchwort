-- A callback changing one field of what its caller hands it, while the
-- caller's array sits in another field, makes no copy and gets no warning:
-- the position the callback changes is judged, not the whole handed
-- argument (`array-copy-callback-position.sw` has the field that holds the
-- array; docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Duo = { left: Array Nat, right: Array Nat }

type Boxed = { inner: Duo, tag: Nat }

def boxed (duo: Duo) (f: Boxed → Nat): Nat := f { inner = duo, tag = 0 }

def withDuo (duo: Duo) (f: Duo → Nat): Nat := f duo

def mk (array: Array Nat): Duo := { left = Array.replicate 3 0, right = array }

def growInner (array: Array Nat): Nat :=
  boxed { left = Array.replicate 3 0, right = array } (b => (b.inner.left.push 1).size)

def keepInner (array: Array Nat): Nat := growInner array + array.size

def growMade (array: Array Nat): Nat := boxed (mk array) (b => (b.inner.left.push 1).size + b.tag)

def keepMade (array: Array Nat): Nat := growMade array + array.size

def growDirect (array: Array Nat): Nat :=
  withDuo { left = Array.replicate 3 0, right = array } (d => (d.left.push 1).size)

def keepDirect (array: Array Nat): Nat := growDirect array + array.size

def hundred: Array Nat := Array.replicate (count := 100) 0

theorem keepInnerInPlace: keepInner.time hundred = 13 := byComputing

theorem keepMadeInPlace: keepMade.time hundred = 16 := byComputing

theorem keepDirectInPlace: keepDirect.time hundred = 12 := byComputing
