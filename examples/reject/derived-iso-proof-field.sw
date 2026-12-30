-- expect-error: E-UNKNOWN-FIELD
-- A type with a proof field gets no generated `T.iso` (D4016): an
-- isomorphism with the tuple of its data fields would lose the proof, so
-- there is none. The error says so, and that the type may declare its own.

import Std (Iso)

type Small = { value: Nat, small: value < 10 }

def Small.pair: Iso Small Nat := Small.iso
