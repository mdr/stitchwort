-- A split reads only the facts that can mention what it splits: `kept` came
-- before the four switches, so it holds none of them, though written out it
-- has nearly a million nodes. The try that closes every case splits
-- `1 ≤ lit a b c d` first and then each switch, 13 splits. Reading `kept` at
-- each took all the steps a try of `cases` has. (SW-8818)
import Std (Bool, Nat)

type Tree = | Leaf (value: Nat) | Node (left: Tree) (right: Tree)

def full (depth value: Nat): Tree := match depth with
  | 0 => Leaf value
  | Succ less =>
    let half := full less value
    Node half half

--| How many of the four switches are on.
def lit (a b c d: Bool): Nat :=
  def pair (none one both: Nat): Nat := if c then (if d then both else one) else (if d then one else none)
  if a then (if b then pair 2 3 4 else pair 1 2 3) else (if b then pair 1 2 3 else pair 0 1 2)

theorem someLit ∀ [rule: Tree → Prop] (value: Nat) (kept: rule (full 18 value)) (a b c d: Bool)
    (either: a = True ∨ b = True):
    1 ≤ lit a b c d :=
  cases
