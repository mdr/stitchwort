-- A function mentioned only in a proof stays out of the generated code
-- (SW-5632): `onlyInProof` appears in the statement of `Boxed`'s proof
-- field and in the proof built for it, both erased at run time.
--
-- run: boxed 3
-- run: boxed 0

import Std (Nat)

def onlyInProof (n: Nat): Nat := n + n + 1

type Boxed = { n: Nat, ok: onlyInProof n ≤ onlyInProof n }

def box (k: Nat): Boxed := { n = k, ok = Nat.leRefl (onlyInProof k) }

export def boxed (k: Nat): Nat := (box k).n
