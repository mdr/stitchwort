-- A `?` for the proof an `[auto]` argument wants, in a branch of an `if` on
-- a `Bool` test: the goal lists what the tests before it say, as `_: P`,
-- though a plain `if`'s branches otherwise have no fact of the test. The
-- equations of the definition can't all be stated, which mustn't lose the
-- goal.
import Std (List, Nat)

def small (n: Nat) [auto ok: n ≤ 5]: Nat := n

def guarded (xs: List Nat) (a x: Nat): Nat := if a >= xs.length || x == 3 then 0 else xs.getLt a [ok := ?]

def inTest (xs: List Nat) (a b x: Nat): Nat :=
  if b > 5 || x == 3 then 0
  else if xs.getLt a [ok := ?] == 2 then 0
  else small b

def twoInAChain (xs ys: List Nat) (a b x: Nat): Nat :=
  if a >= xs.length || x == 3 then 0
  else if xs.getLt a [ok := ?] == x then 0
  else if b >= ys.length || x == 4 then 0
  else ys.getLt b [ok := ?]

def inLocal (xs: List Nat) (a x: Nat): Nat :=
  def go (k: Nat): Nat :=
    if a >= xs.length || k == 3 then 0
    else if xs.getLt a [ok := ?] == k then 0
    else small k [ok := ?]
  go x

def inLambda (xs indices: List Nat): List Nat :=
  indices.map (i => if i >= xs.length || i == 3 then 0 else xs.getLt i [ok := ?])
