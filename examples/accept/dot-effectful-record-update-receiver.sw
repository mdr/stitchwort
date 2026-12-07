-- A dot call that performs, on a record update `{ p | f = e }`: the update
-- has `p`'s type, so the call is seen to perform before the receiver is
-- elaborated (SW-3861).
import Std (Fail, Nat)

type Modes = { allow: Option Nat, depth: Nat }

def Modes.peek (m: Modes): {Fail} Nat := match m.allow with
  | Some n => n
  | None => Fail.fail "nothing allowed"

def peekAfter (modes: Modes) (before: Nat): {Fail} Nat := match { modes | allow = Some before }.peek with | n => n

def direct (modes: Modes): {Fail} Nat := { modes | depth = 2 }.peek
