-- expect-error: E-NO-TIME
-- `Bytes` has no times yet: at run time it is a buffer whose operations are
-- natives, so a time derived from its definitions on a list would count
-- another program (`length` is one step when run, a step a byte as
-- defined). Asking for the time of a definition that uses one is refused.
namespace TimeBytes

import Std (Bytes, Nat)

def size (bytes: Bytes): Nat := bytes.length

theorem sizeTime ∀ (bytes: Bytes): size.time bytes ≤ 2 := arithmetic
