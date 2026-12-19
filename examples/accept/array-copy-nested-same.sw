-- expect-warning: W-ARRAY-COPY
-- The array's own nested field read again after the change still holds it,
-- so the change copies; only the other fields are free
-- (`array-copy-nested-other-field.sw`, docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Duo = { left: Array Nat, right: Array Nat }

type Boxed = { inner: Duo, tag: Nat }

def readSame (b: Boxed): Nat := (b.inner.left.push 1).size + b.inner.left.size
