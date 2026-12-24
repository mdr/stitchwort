-- expect-error: E-TYPE-MISMATCH
-- A method that performs an ability, called on a constructor, isn't run:
-- the message says to write `Refusal.refuse NoSuchTool`.
import Std (Fail)
import Std.Fail (fail)

type Refusal = | NoSuchTool

def Refusal.refuse: Refusal → {Fail} a
  | NoSuchTool => fail "no tool"

def get (found: Option Nat): {Fail} Nat :=
  let Some n := found else NoSuchTool.refuse
  n
