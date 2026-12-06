-- expect-warning: L-CONDITIONAL-ITEM
-- `..(if c then [x] else [])` in a list literal is the guarded item
-- `if c => x`, and `xs ++ (if c then [x] else [])` is the list
-- `[..xs, if c => x]`: the lint `conditional-item` (a hint)
-- says so, and its fix writes the item, as the same term.
import Std (Nat, Bool, List)

def middle (c: Bool) (a b: Nat): List Nat := [a, ..(if c then [b + 1] else []), b]

def sum (c: Bool) (a b: Nat): List Nat := [a, ..(if c && a < b then [a + b] else [])]

def after (c: Bool) (xs: List Nat) (n: Nat): List Nat := xs ++ (if c then [n] else [])

def chain (c: Bool) (xs ys: List Nat) (n: Nat): List Nat := xs ++ ys ++ (if c then [n] else [])

def spreadOnly (c: Bool) (xs: List Nat): List Nat := [..xs, ..(if c then [xs.length] else [])]
