-- expect-error: E-PARSE
-- `n + 1` isn't a pattern; the message points to `Succ n`.

def pred: Nat → Nat
  | 0 => 0
  | n + 1 => n
