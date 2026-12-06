-- Std lemmas that came out of AoC 2026 day 6: facts about `find`, `findMap`,
-- `filterMap`, `Vec.toList.get`, the mapped `rangeFrom`, and the `Set.only` and
-- `Vec.toSet` functions.

import Std (Fin, List, Nat, Option, Set, Vec)

theorem findNoneIsFalse: [1, 2, 3].find (x => x == 5) = None → ∀ (x ∈ [1, 2, 3]) => (x == 5) = False := none x member =>
  List.findNoneFails [1, 2, 3] (x => x == 5) none x member

theorem findMapSucceeds: ∃ (z: Nat) => [1, 2, 3].findMap (x => if x > 1 then Some (x * 2) else None) = Some z :=
  List.findMapOfMem [1, 2, 3] (x => if x > 1 then Some (x * 2) else None) 3 6 (Inr (Inr (Inl byComputing))) byComputing

def onlyTwo: Nat → Option Nat := match some | 2 => 20

theorem filterMapSingle: [1, 2, 3].filterMap onlyTwo = [20] :=
  List.filterMapOnly
    [1, 2, 3]
    onlyTwo
    2
    20
    ((List.noRepeatsIff [1, 2, 3]).forward byComputing)
    (Inr (Inl byComputing))
    byComputing
    (x member y gives => match x with | 2 => byComputing)

theorem vecGet ∀ (v: Vec Nat 3) (index: Fin 3): v.toList.get index.toNat = Some (v.get index) := Vec.toListGet v index

theorem rangeGet: ((List.rangeFrom 4 10).map (x => x * 2)).get 2 = Some 24 := List.getMapRangeFrom (x => x * 2) 4 10 2

theorem vecToSet: (VCons 3 (VCons 1 (VCons 3 VNil)): Vec Nat 3).toSet.toList = [1, 3] := byComputing

theorem onlyOfSingleton: (Set.singleton 7: Set Nat).only = Some 7 := byComputing
