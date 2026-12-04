namespace Probe.P02

import Std (Set, Map, Option, NonEmptyList, List)

-- Stage 0, question 2: one parameter, the element type as a Type field (d2).
type ToListI (c: Type): Type 1 = { item: Type, toList: c → List item }

def optionI: ToListI (Option a) := { item = a, toList = Option.toList }
def setI [auto ord: Ord k]: ToListI (Set k) := { item = k, toList = s => Set.toList s }
def mapI [auto ord: Ord k]: ToListI (Map k v) := { item = (k, v), toList = m => Map.toList m }

-- (1) Concrete: does an instance's item unfold to the element type?
def optNats (o: Option Nat): List Nat := optionI.toList o
def optSum (o: Option Nat): Nat := (optionI.toList o).foldLeft 0 (a b => a + b)
def setPairs (m: Map Nat Text): List (Nat, Text) := mapI.toList m

-- (2) Generic: item is opaque; a spread must be a List d.item.
def spreadI [c: Type] (d: ToListI c) (e: c): List d.item := [..d.toList e]

-- (4) Use at a known instance: inference must see optionI.item = Nat.
def useSpread: List Nat := spreadI optionI (Some 3)
def useSpread2: List Nat := [0, ..spreadI optionI (Some 3)]
def useSpread3: List Nat := [0, ..spreadI setI (Set.fromList [2, 1])]
theorem t1: useSpread = [3] := byComputing
