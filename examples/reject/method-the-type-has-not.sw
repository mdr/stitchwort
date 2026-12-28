-- expect-error: E-UNKNOWN-NAME
-- A method that the type of a constructor or of a capitalised definition
-- hasn't: the message says so, as it does for a variable (`onVariable`). A
-- constructor that takes arguments is no value yet, so `Late.nothing` is only
-- an unknown name.
type Refusal =
  | NoSuchTool
  | Late (days: Nat)

def Refusal.size: Refusal → Nat
  | _ => 1

def Usual: Refusal := NoSuchTool

def onVariable (r: Refusal): Nat := r.nothing

def onConstructor: Nat := NoSuchTool.nothing

def misspelt: Nat := NoSuchTool.sise

def onDefinition: Nat := Usual.nothing

def withArgument: Nat := NoSuchTool.nothing 3

def onFunction: Nat := Late.nothing
