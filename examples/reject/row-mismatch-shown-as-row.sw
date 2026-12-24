-- expect-error: E-TYPE-MISMATCH
-- A row in a type's argument is shown as a row, `Handlers {Now | _}`, when
-- it doesn't fit.
import Std.Effect (Effects)

ability Now where
  now: () → {Now} Nat

type Handlers (e: Effects) = { run: () → {e} Nat }

def handler (run: () → {e} Nat): Handlers e := { run }

def handlers: List (Handlers e) := [handler (() => Now.now ())]
