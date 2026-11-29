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

-- A receiver whose type is known only once it's checked (an `if`, a
-- `match`): its row, in a pure context, is still settled as the empty one,
-- so a `let` bound to the call is a list too (SW-5169).
theorem foldMappedIf ∀ (total: Nat) (c: Bool) (xs ys zs: List Nat):
    fold total (List.map (if c then xs else ys) (k => k + 1) ++ zs)
      = fold (fold total (List.map (if c then xs else ys) (k => k + 1))) zs :=
  let picked := (if c then xs else ys).map (k => k + 1)
  calc fold total (picked ++ zs)
    _ = fold (fold total picked) zs := foldAppend total picked zs

theorem sameFoldIf ∀ (total: Nat) (c: Bool) (xs ys zs: List Nat):
    fold (fold total ((if c then xs else ys).map (k => k))) zs
      = fold (fold total ((if c then xs else ys).map (k => k))) zs :=
  let picked := (if c then xs else ys).map (k => k)
  let same: fold (fold total picked) zs = fold (fold total picked) zs := byComputing
  same

-- A `match` written again is another hidden function, so the statements
-- name it once, in a `let`.
theorem foldMappedMatch ∀ (total n: Nat) (xs ys zs: List Nat):
    let picked :=
      (match n with
        | 0 => xs
        | _ => ys).map
        (k => k + 1)
    fold total (picked ++ zs) = fold (fold total picked) zs :=
  foldAppend total _ zs

theorem appendMappedIf ∀ (c: Bool) (xs ys zs: List Nat):
    (if c then xs else ys).map (k => k) ++ zs = (if c then xs else ys).map (k => k) ++ zs :=
  byComputing
