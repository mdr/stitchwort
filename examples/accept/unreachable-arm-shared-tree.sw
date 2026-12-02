-- No warning, and no slow check: both sides of `h` are a tree with two
-- equal subtrees, 2^28 nodes unshared. The search for a clash inside it
-- gives up after a fixed number of fields.

import Std (Nat)

type Tree = | Leaf | Node (l: Tree) (r: Tree)

def full: Nat -> Tree
  | Zero => Leaf
  | Succ n => (let t := full n; Node t t)

theorem slow ∀ (n: Nat) (h: full 28 = full 28): n = n := match n with
  | Zero => byComputing
  | Succ _ => byComputing
