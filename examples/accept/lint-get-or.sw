-- expect-warning: L-GET-OR
-- A `Map`'s `get` straight into `getOrElse`, in each spelling: `m.getOr key
-- fallback` says it in one call. The lint `get-or` (a hint) says so, and its
-- fix is convertible: `Map.getOr` is defined as the first spelling.
import Std (Map, Nat, Option)

def piped (m: Map Nat Nat) (key: Nat): Nat := m.get key |> .getOrElse 0

def dotted (m: Map Nat Nat) (key: Nat): Nat := (m.get key).getOrElse 7

def applied (m: Map Nat Nat) (key: Nat): Nat := Option.getOrElse (Map.get m key) 1

def computed (m: Map Nat Nat) (key: Nat): Nat := m.get (key + 1) |> .getOrElse (key * 2)

def pipedFull (m: Map Nat Nat) (key: Nat): Nat := Map.get m key |> .getOrElse 3

-- `Option` stays used once the fixes have taken the other mentions out.
def found (m: Map Nat Nat) (key: Nat): Option Nat := m.get key
