-- expect-error: E-UNKNOWN-NAME
-- A name that means nothing ends the tries at a declaration, and the errors
-- of its other arms are still reported.
namespace Example

import Std (Nat, Option)

def shown (found other: Option Nat): Nat := match found with
  | None => "none"
  | Some n =>
    match other with
      | None => nowhere n
      | Some m => m
