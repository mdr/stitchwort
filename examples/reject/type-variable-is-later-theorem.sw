-- expect-error: E-MUTUAL-SIGNATURE
-- `List a` means the theorem `a` below, which uses `sameLength`: the error
-- says so once, though the type uses the name twice.

theorem sameLength (xs: List a) (ys: List a): xs.length = xs.length := byComputing

theorem a (xs: List b): xs.length = xs.length := sameLength xs xs
