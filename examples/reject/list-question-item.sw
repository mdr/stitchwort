-- expect-error: E-PARSE
-- `?x` as a list item is not Dart's optional element: `?` is a hole, so it
-- would be a hole applied to `x`. The error points to spreading the option.
import Std (List, Nat, Option)

def items (opt: Option Nat): List Nat := [0, ?opt]
