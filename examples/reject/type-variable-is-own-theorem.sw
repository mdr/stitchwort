-- expect-error: E-MUTUAL-SIGNATURE
-- `List a` in the type of the theorem `a` means the theorem itself.

theorem a (xs: List a): xs.length = xs.length := byComputing
