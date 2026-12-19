-- A field path is compared whole: changing `b.inner.left` while
-- `b.inner.right` is read, or while the record update `{ b.inner | left =
-- … }` keeps `right`, holds nothing of the array changed, as it doesn't on
-- a record directly (`array-copy-other-field.sw`; `array-copy-nested-same.sw`
-- has the field itself read again; docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Duo = { left: Array Nat, right: Array Nat }

type Boxed = { inner: Duo, tag: Nat }

def readOther (b: Boxed): Nat := (b.inner.left.push 1).size + b.inner.right.size

def updateInner (b: Boxed): Duo := { b.inner | left = b.inner.left.push 1 }

def updateDirect (duo: Duo): Duo := { duo | left = duo.left.push 1 }

def hundred: Boxed :=
  { inner = { left = Array.replicate (count := 100) 0, right = Array.replicate (count := 100) 0 }, tag = 0 }

theorem readOtherInPlace: readOther.time hundred = 9 := byComputing

theorem updateInnerInPlace: updateInner.time hundred = 6 := byComputing
