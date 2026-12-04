namespace Probe.P03

import Std (Set, Map, Option, List)
import Probe.P02 (ToListI, optionI, setI, mapI, spreadI)

-- Inference must see through `optionI.item` to Nat: the lambda's parameter
-- types come from the list's element type, and `+` needs them to be Nat.
def sumOpt (o: Option Nat): Nat := (optionI.toList o).foldLeft 0 (a b => a + b)
def sumSet (s: Set Nat): Nat := (setI.toList s).foldLeft 0 (a b => a + b)
def firstKeys (m: Map Nat Text): List Nat := (mapI.toList m).map (p => p.fst)
-- Unifying `?item` (a metavariable) with `optionI.item`.
def viaSpread (o: Option Nat): List Nat := [1, ..spreadI optionI o, 2]
def viaMapSpread (m: Map Nat Text): List Text := (spreadI mapI m).map (p => p.snd)
