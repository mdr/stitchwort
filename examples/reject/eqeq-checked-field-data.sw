-- expect-error: E-INSTANCE-NONE
-- A checked field never stops `==` being derived (D4187), so when a record
-- with one has no `==`, the note names the data field that can't be
-- compared (`price`, whose type has a function in it), not the proof.

import Std (Nat)

type Rate = { perGram: Nat → Nat }

type Quote = { grams: Nat, price: Rate, ok: 1 ≤ grams ∧ grams ≤ 30000 }

def same (a b: Quote): Bool := a == b
