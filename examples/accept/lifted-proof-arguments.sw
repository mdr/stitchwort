-- The other proofs a computing definition passes for a proof parameter
-- become hidden theorems too, as its tactics do
-- (examples/accept/decreasing-lifted-proof.sw): one `auto` finds (here an
-- index's bound, `1 < xs.length` gives `0 < xs.length`), and one given by
-- name as a plain proof term. The definition calls `firstOf.%proof1` and
-- `twoMore.%proof1`, so it mentions each proof by its statement only.
-- `byComputing` still runs the definitions through them.

import Std (List, Nat)

def firstOf (xs: List Nat) (fallback: Nat): Nat := if 1 < xs.length then xs.getLt 0 else fallback

theorem firstOfPair: firstOf [7, 8] 0 = 7 := byComputing

def less (a b: Nat) [auto fits: b <= a]: Nat := a - b

def twoMore (n: Nat): Nat := less (n + 2) n [fits := Nat.leAddRight n 2]

theorem twoMoreOf5: twoMore 5 = 2 := byComputing

test "firstOf" := firstOf [3] 9 == 9

-- An `auto` proof inserted on the way to a named argument is lifted too: `p`'s
-- is `afterNamed.%proof1`, and `q`'s, given by name, is `afterNamed.%proof2`.
def both (a b: Nat) [auto p: b ≠ 0] [auto q: a ≠ 0]: Nat := a % b + b % a

def afterNamed (x y: Nat): Nat := both (Succ x) (Succ y) [q := Nat.succNotZero x]

theorem afterNamedOf: afterNamed 2 3 = 4 := byComputing
