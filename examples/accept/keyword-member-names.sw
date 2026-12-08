-- Right after a single `.` a keyword is an ordinary name, so a function
-- named by one is called with a dot, as a method section, or qualified:
-- `iso.then other`, `.then other`, `Iso.then a b`. After `..` it stays a
-- keyword, so the spread `[..if c then xs else ys]` still reads.

import Std (Iso, Pair)

def swap: Iso (Pair Nat Bool) (Pair Bool Nat) :=
  { to = p => (p.snd, p.fst), from = q => (q.snd, q.fst), fromTo = p => byComputing, toFrom = q => byComputing }

def there: Iso (Pair Nat Bool) (Pair Nat Bool) := swap.then swap.flipped

test "a dot call to a method named then" := there.to (1, True) == (1, True)

test "then as a method section" := ([swap].map (.then swap.flipped)).map (.to (2, False)) == [(2, False)]

test "a dot then inside an if's then" := if True then (swap.then swap.flipped).from (3, True) == (3, True) else False

test "the qualified name still works" := (Iso.then swap swap.flipped).to (4, False) == (4, False)

test "a spread of an if keeps its keywords" := [0, ..if True then [1] else [2]] == [0, 1]
