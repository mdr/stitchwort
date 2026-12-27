-- expect-error: E-STD-INTERNAL
-- `Empty` isn't a pattern of a list or an option, whatever is imported: the
-- error says what is.
import Std (List, Nat, Option)
import Std.Effect.Effects (Empty)

def count (xs: List Nat): Nat := match xs with
  | Empty => 0
  | _ => 1

def orZero (x: Option Nat): Nat := match x with
  | Some n => n
  | Empty => 0
