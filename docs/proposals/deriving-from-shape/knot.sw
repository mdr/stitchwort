-- expect-error: E-TYPE-MISMATCH
-- Why codes.sw stops at recursive types. A code can hold "another type and
-- its encoder" only one universe up (`Code: Type 1`), and then a recursive
-- type's code and its encoder each need the other: while `Tree.toJson` is
-- being checked `Tree.code` has no body yet, so `Code.Value Tree.code` is
-- not known to be `List Tree`. (In Haskell laziness ties this knot.)
namespace Knot

import Std (List, Nat)

type Json = | JNumber (number: Nat) | JList (items: List Json)

type Code: Type 1 =
  | CNat
  | CList (item: Code)
  | COther (a: Type) (encode: a → Json)

def Code.Value: Code → Type
  | CNat => Nat
  | CList item => List (Code.Value item)
  | COther a _ => a

def Code.encode: (code: Code) → Code.Value code → Json
  | CNat, n => JNumber n
  | CList item, xs => JList (Code.encodeAll item xs)
  | COther _ encode, x => encode x

def Code.encodeAll: (code: Code) → List (Code.Value code) → List Json
  | _, [] => []
  | code, [x, ..rest] => [Code.encode code x, ..Code.encodeAll code rest]

type Tree = | Leaf (n: Nat) | Node (children: List Tree)

def Tree.code: Code := CList (COther Tree Tree.toJson)

def Tree.toJson: Tree → Json
  | Leaf n => JNumber n
  | Node children => Code.encode Tree.code children
