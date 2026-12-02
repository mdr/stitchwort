import Std.Cost (O)

theorem linear: List.reverse.time ∈ O (n) where n := xs.length :=
  Cost.ofLe _ _ 1 2 (xs => arithmetic [reverseTimeIs xs])

theorem two: len2.time ∈ O (n + m) where n := xs.length, m := ys.length := ?

theorem quiteLongNameForAQuadraticBound ∀ (k: Nat):
    someFunctionWithALongName.time ∈ O (n * n) where n := xs.length, fTime := x => k :=
  ?
