-- A dot call on a call of a parameter (`(keys x).map f`, with `keys: Nat →
-- List Nat`) is found before its receiver is checked, as `ks.map f` is, so
-- in a pure context its row is settled as the empty one. A `let` bound to it
-- is then a list, and a line about it holds the list itself, not `runPure`
-- of it, which a proof can't see through (SW-5146).
import Std (Eq, List, Nat)

def fold (total: Nat) (xs: List Nat): Nat := match xs with
  | [] => total
  | [x, ..rest] => fold (total + x) rest

theorem foldAppend ∀ (total: Nat) (xs ys: List Nat): fold total (xs ++ ys) = fold (fold total xs) ys := match xs with
  | [] => byComputing
  | [x, ..rest] => foldAppend (total + x) rest ys

theorem foldMapped ∀ (total: Nat) (keys: Nat → List Nat) (x: Nat) (ys: List Nat):
    fold total ([for k in keys x => k + 1] ++ ys) = fold (fold total [for k in keys x => k + 1]) ys :=
  let firsts := (keys x).map (k => k + 1)
  calc fold total (firsts ++ ys)
    _ = fold (fold total firsts) ys := foldAppend total firsts ys

theorem sameFold ∀ (total: Nat) (keys: Nat → List Nat) (x: Nat) (ys: List Nat):
    fold (fold total [for k in keys x => k]) ys = fold (fold total [for k in keys x => k]) ys :=
  let firsts := (keys x).map (k => k)
  let same: fold (fold total firsts) ys = fold (fold total firsts) ys := byComputing
  same

-- As an operand of `++`, whose type is read before it's compared.
theorem appendMapped ∀ (keys: Nat → List Nat) (x: Nat) (ys: List Nat):
    (keys x).map (k => k) ++ ys = (keys x).map (k => k) ++ ys :=
  byComputing

def mappedFirst (keys: Nat → List Nat) (x: Nat) (ys: List Nat): List Nat := (keys x).map (k => k + 1) ++ ys

-- With more than one argument.
def pickKeys (keys: Nat → Nat → List Nat) (x: Nat): List Nat :=
  let picked := (keys x 2).map (k => k * 2)
  picked ++ (keys 3 x).map (k => k)

test "mapped first" := mappedFirst (k => [k, k]) 1 [5] == [2, 2, 5]
test "picked keys" := pickKeys (a b => [a, b]) 1 == [2, 4, 3, 1]
