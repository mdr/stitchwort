-- expect-error: E-PARSE
-- A `${…}` inside a `"…"` string stays on one line.
def example (x y: Nat): Text := "total: ${x +
  y}"
