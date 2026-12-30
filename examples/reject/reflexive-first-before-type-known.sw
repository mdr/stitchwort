-- expect-error: E-TYPE-MISMATCH
-- Nothing says what `size` takes until `size b`, after `size size`, which is
-- then wrong: the message is about that, not about two sides that don't
-- compute alike (SW-5207).
import Std (List, Nat)

type Box = { items: List Nat }

theorem bound ∀ (b: Box): b.items.length = b.items.length :=
  let size := r => r.items.length
  let same := (byComputing: size size = size b)
  same
