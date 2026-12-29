-- expect-error: E-REFL
-- The two sides of a counterexample are left out where both are cut off before they differ, as what follows says where that is (SW-8500).
import Std (List, Nat, byComputing)

theorem alikeForLong: List.range 0 60 = List.range 0 59 ++ [7] := byComputing

theorem differAtOnce: List.range 0 60 = List.range 1 60 := byComputing

theorem inFull: List.range 0 3 = List.range 0 2 ++ [7] := byComputing
