-- expect-error: E-ABILITY
-- A `let` runs the call it is given, a method on a constructor as any other:
-- the message says to write the call inside the handler.
import Std (Fail)
import Std.Fail (fail)

type Refusal = | NoSuchTool

def Refusal.refuse: Refusal → {Fail} Nat
  | NoSuchTool => fail "no tool"

def inHandler (): Result Nat Text := Fail.toResult (() => NoSuchTool.refuse)

def later (): Result Nat Text :=
  let c := NoSuchTool.refuse
  Fail.toResult (() => c)
