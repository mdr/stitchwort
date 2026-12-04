namespace Probe.P01

import Std (Set, Map, Option, NonEmptyList, List)

-- Stage 0, question 1: ToList as a plain record passed by hand.
type ToListDict (c: Type) (item: Type): Type = { toList: c → List item }

type Bag3 = { a: Nat, b: Nat, c: Nat }

def Bag3.toList (x: Bag3): List Nat := [x.a, x.b, x.c]

def listDict: ToListDict (List a) a := { toList = xs => xs }
def optionDict: ToListDict (Option a) a := { toList = Option.toList }
def nelDict: ToListDict (NonEmptyList a) a := { toList = NonEmptyList.toList }
def setDict [auto ord: Ord k]: ToListDict (Set k) k := { toList = s => Set.toList s }
def mapDict [auto ord: Ord k]: ToListDict (Map k v) (k, v) := { toList = m => Map.toList m }
def bag3Dict: ToListDict Bag3 Nat := { toList = Bag3.toList }

-- A generic function: spread any container into a list.
def spreadAll [c item: Type] (d: ToListDict c item) (xs: List c): List item := xs.flatMap (x => d.toList x)

-- A generic function that inserts a spread, as `[..e]` would.
def spreadOne [c item: Type] (d: ToListDict c item) (extra: item) (e: c): List item := [extra, ..d.toList e]

-- A generic lemma, reused at two instances.
theorem memViaToList ∀ [c item: Type] (d: ToListDict c item) (e: c) (x: item)
    (h: x ∈ d.toList e):
    x ∈ spreadAll d [e] :=
  List.memFlatMapIntro (x => d.toList x) e x [e] (Inl byComputing) h

test "option" := spreadAll optionDict [Some 1, None, Some 3] == [1, 3]
test "nel" := spreadAll nelDict [NonEmptyList.cons 1 [2], NonEmptyList.singleton 3] == [1, 2, 3]
test "bag3" := spreadAll bag3Dict [{ a = 1, b = 2, c = 3 }] == [1, 2, 3]
test "set" := spreadOne setDict 0 (Set.fromList [3, 1, 2]) == [0, 1, 2, 3]
test "map" := spreadOne mapDict (0, 0) (Map.fromList [(2, 5), (1, 4)]) == [(0, 0), (1, 4), (2, 5)]

-- The lemma reused at two instances.
theorem useOption: 3 ∈ spreadAll optionDict [Some 3] := memViaToList optionDict (Some 3) 3 (Inl byComputing)
theorem useBag3: 2 ∈ spreadAll bag3Dict [{ a = 1, b = 2, c = 3 }] :=
  memViaToList bag3Dict { a = 1, b = 2, c = 3 } 2 (Inr (Inl byComputing))
