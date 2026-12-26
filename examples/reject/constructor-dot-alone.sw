-- expect-error: E-PARSE
-- A constructor with a dot and no type before it, as Swift and Lean write one
-- whose type is known: the error says to write the type (SW-8705).
import Std (List, Nat, Option)

type Opened =
  | Opened (id: Nat)
  | Rejected

def isRejected (opened: Opened): Bool := match opened with
  | .Rejected => True
  | Opened _ => False

def anyRejected (all: List Opened): Bool := match all with
  | [.Rejected] => True
  | _ => False

def refuse (id: Nat): Opened := .Rejected

def refuseSome (id: Nat): Option Opened := Some .Rejected

def refuseAll (id: Nat): List Opened := [.Rejected, Opened.Rejected, Rejected]
