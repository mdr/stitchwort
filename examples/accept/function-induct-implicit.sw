-- A `match` that is a definition's whole body and is on an implicit parameter it
-- writes gives the definition its equations and its `f.induct`, as one on an
-- explicit parameter does (SW-9101).
import Std (Nat)

def climb [left: Nat] (n: Nat): Nat := match left with
  | Zero => n
  | Succ l => climb [left := l] (Succ n)

theorem climbs ∀ [left: Nat] (n: Nat): climb [left := left] n = left + n := match induct climb [left := left] n with
  | eq1 n => arithmetic
  | eq2 l n ih => arithmetic

-- Beside an explicit one.
def both [left: Nat] (n: Nat): Nat := match left, n with
  | Zero, m => m
  | Succ l, Zero => Succ l
  | Succ l, Succ m => both [left := l] m

theorem bothFromZero ∀ (n: Nat): both [left := 0] n = n := both.eq1 n

-- With a `decreasing` measure.
def fall [left: Nat] (n: Nat): Nat
    decreasing left
:=
  match left with
    | Zero => n
    | Succ l => fall [left := l] (Succ n)

theorem falls ∀ [left: Nat] (n: Nat): fall [left := left] n = left + n := match induct fall [left := left] n with
  | eq1 n => arithmetic
  | eq2 l n ih => arithmetic

-- One that doesn't recurse has its equations.
def orElse [left: Nat] (n: Nat): Nat := match left with
  | Zero => n
  | Succ l => l

theorem orElseSucc ∀ (l n: Nat): orElse [left := Succ l] n = l := orElse.eq2 n l
