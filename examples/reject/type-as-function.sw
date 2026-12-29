-- expect-error: E-TYPE-MISMATCH
-- A type isn't the function that makes its values, as a class's name is in
-- another language: each error says how a value of the type is written.
import Std (List, Nat)

type ToolId = { value: Nat }

type Size = { width: Nat, height: Nat, depth: Nat := 1 }

type Shape = | Circle (radius: Nat) | Dot

def ids (numbers: List Nat): List ToolId := numbers.map ToolId

def sizes (numbers: List Nat): List Size := numbers.map Size

def shapes (numbers: List Nat): List Shape := numbers.map Shape

def texts (numbers: List Nat): List Nat := numbers.map Nat

def first (number: Nat): ToolId := ToolId number
