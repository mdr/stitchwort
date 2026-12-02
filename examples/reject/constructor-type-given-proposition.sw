-- expect-error: E-UNIVERSE
-- `Some h` makes `Option`'s parameter the proposition `1 = 1`, which isn't
-- a `Type`: the error is at the constructor.

theorem kept ∀ (h: 1 = 1): 1 = 1 := (let o := Some h; h)
