-- A record literal whose type isn't imported: the error says which type has
-- its fields. The proof that `limited` asks for isn't found in `new`, whose
-- type nobody has said.
namespace A.Work

import A (Payments)

def collect (amount: Nat): Nat :=
  let new := { amount, currency = "gbp" }
  Payments.limited 3 + new.amount
