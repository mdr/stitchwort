-- expect-error: E-TYPE-MISMATCH
-- A local helper may call the definition it is in, so what is wrong here is
-- only the helper's result type (SW-9332).
namespace Probe

import Std (Nat)

def countdown (n: Nat): {Partial} Nat :=
  def next (m: Nat): {Partial} Bool := countdown m
  if n == 0 then 0 else 1
