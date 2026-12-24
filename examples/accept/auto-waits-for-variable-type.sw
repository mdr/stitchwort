-- An automatic proof isn't filled in with a variable whose type nothing has
-- said yet: it waits until the type is known, here from the default type of
-- the list's literals (SW-8088). A variable whose type nothing else says is
-- still taken, which says its type.
namespace AutoWaitsForType

import Std (Nat, List)

def least (n: Nat) [auto fits: n ≤ 3]: Nat := n

def same (n m: Nat) [auto fits: n = m]: Nat := n

def once: List Nat := [1, 2].map (k => same 1 1)

def nested: List (List Nat) := [1, 2].map (k => [3, 4].map (j => least 2 + j))

def beside: List Nat := [1, 2].map (k => least 2 + k)

-- The parameter is a proof, said only where the lambda is used.
def given (h: 2 ≤ 3): Nat := (k => least 2) h

def onProof [p: Prop] (f: p → Nat): Nat := 1

def said: Nat := onProof (k => least 2)

def saidInLet: Nat :=
  let f := k => least 2
  1

test "found once the types are known" := once == [1, 1] ∧ nested == [[5, 6], [5, 6]] ∧ beside == [3, 4]
