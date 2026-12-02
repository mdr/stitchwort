-- expect-error: E-UNIVERSE
-- In a statement too: `[h]` is a list of proofs, which `List.length` can't
-- take, since its element type `a` is a `Type`.

theorem one ∀ (h: 1 = 1): [h].length = 1 := byComputing
