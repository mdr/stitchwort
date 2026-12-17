-- expect-error: E-PARSE
-- A plain string with no closing quote keeps the "isn't closed" message.
def example (x: Nat): Text := "total: ${x} and
