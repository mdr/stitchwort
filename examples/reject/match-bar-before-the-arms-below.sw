-- `match |` starts a case lambda whose first arm is on the same line. With the
-- arms on the lines below, each with its own `|`, there is one too many: the
-- error says which to drop (SW-9367).
-- expect-error: E-PARSE
import Std (Nat, Option)

def size (found: Option Nat): Nat := found |> match |
  | Some n => n
  | None => 0
