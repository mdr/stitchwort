-- expect-error: E-PARSE
-- `match` is a keyword, so a definition's last name part can't be `match`: `s.match` reads it as the keyword.
type Shape = { side: Nat }

def Shape.match (s: Shape): Nat := 1
