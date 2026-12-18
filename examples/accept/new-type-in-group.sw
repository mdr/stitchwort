-- A `new` type in a recursive group: `Rose` is built and matched by its
-- name, and `Wrap2` mentions it as a type, as it would if `Rose` stood alone
-- (SW-5717).

import Std (List, Nat)

type Rose = new (List Wrap2)
type Wrap2 = | MkW (r: Rose)

def Wrap2.size: Wrap2 -> Nat
  | MkW r => 1

def leaf: Rose := Rose []

def pair: Rose := Rose [MkW leaf, MkW leaf]

test "a rose built and read" := pair.value.length == 2
test "its wrapper" := (MkW leaf).size == 1

-- The group's derived instances (SW-7181): `Show Wrap2` needs `Show Rose`,
-- which needs `Show Wrap2`.
test "wrappers are equal" := MkW pair == MkW pair
test "wrappers differ" := MkW pair != MkW leaf
test "a wrapper's text" := "${MkW pair}" == "MkW (Rose [MkW (Rose []), MkW (Rose [])])"
test "a rose's text" := "${pair}" == "[MkW (Rose []), MkW (Rose [])]"
