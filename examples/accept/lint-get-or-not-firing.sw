-- `get-or` fires only for a `Map`'s `get` straight into the library's
-- `getOrElse`: a `List`'s `get`, a named option, a `getOrElse` on something
-- else, `getOr` already written and a theorem's statement are left alone.
import Std (List, Map, Nat, Option)

def listGet (xs: List Nat) (i: Nat): Nat := xs.get i |> .getOrElse 0

def named (m: Map Nat Nat) (key: Nat): Nat :=
  let found := m.get key
  found.getOrElse 0 + found.getOrElse 1

def written (m: Map Nat Nat) (key: Nat): Nat := m.getOr key 0

def plain (m: Map Nat Nat) (key: Nat): Option Nat := m.get key

def other (o: Option Nat): Nat := o.getOrElse 0

@[allow "get-or"]
def allowed (m: Map Nat Nat) (key: Nat): Nat := m.get key |> .getOrElse 0

theorem getOrIsGet ∀ (m: Map Nat Nat) (key: Nat): m.get key |> .getOrElse 0 = m.getOr key 0 := byComputing
