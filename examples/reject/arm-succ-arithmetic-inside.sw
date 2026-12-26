-- expect-error: E-PARSE
-- `n + 1` isn't a pattern inside another one either: in a tuple, a list, a
-- constructor's field or a record, the message points to `Succ n`.

def first: (Nat, Nat) → Nat
  | (n + 1, _) => n
  | _ => 0

def second: (Nat, Nat) → Nat
  | (_, n + 1) => n
  | _ => 0

def inList: List Nat → Nat
  | [n + 1] => n
  | _ => 0

def inField: Option Nat → Nat
  | Some (n + 1) => n
  | _ => 0

type Box = { size: Nat }

def inRecord: Box → Nat
  | { size = n + 1 } => n
  | _ => 0
