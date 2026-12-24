-- expect-error: E-PARSE
-- A row of abilities can't be a type's argument: abilities go on a
-- function's arrow.
import Std.Effect (Effects)

ability Now where
  now: () → {Now} Nat

type Handlers (e: Effects) = { run: () → {e} Nat }

def handlers: Handlers {Now} := { run = () => Now.now () }
