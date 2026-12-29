-- expect-error: E-ARITY
-- A type with parameters written for the function that makes one: the note
-- says how a value is made, as for a type without (`numbers.map ToolId`).
import Std (List, Nat)

type Box (a: Type) = { get: a }

type Perhaps (a: Type) = | Nothing | Just (value: a)

def boxes (numbers: List Nat): List (Box Nat) := numbers.map Box

def perhaps (numbers: List Nat): List (Perhaps Nat) := numbers.map Perhaps
