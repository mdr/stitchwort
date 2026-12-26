-- expect-error: E-TYPE-MISMATCH
-- `List a` means the theorem `a` above, whose statement isn't `Type`.

theorem a: 1 + 1 = 2 := byComputing

theorem sameLength (xs: List a): xs.length = xs.length := byComputing
