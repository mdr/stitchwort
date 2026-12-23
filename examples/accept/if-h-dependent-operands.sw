-- A named condition whose later operands have types that mention an earlier
-- one, which is decided with its operands as variables.
import Std (Decidable, List, Nat)

def slow (n: Nat): Nat := match n with
  | 0 => 3
  | Succ m => slow m

type Tag (n: Nat) = | MkTag (v: Nat)

def Tag.val [n: Nat] (t: Tag n): Nat := match t with | MkTag v => v

def Same (n: Nat) (x y: Tag n): Prop := x.val = y.val

def Apart (n k: Nat) (x: Tag n): Prop := x.val = k

def mk (n: Nat): Tag n := MkTag (n + 1)

def joined (a b: Nat): Nat := if h: b = 1 ∧ Same (a + 2) (mk (a + 2)) (mk (a + 2)) then 1 else 0

def onLeft (a b: Nat): Nat := if h: Same (slow 5) (mk (slow 5)) (mk (slow 5)) ∧ b = 1 then 1 else 0

def between (b: Nat): Nat := if h: b = 1 ∧ Apart (slow 5) (slow 6) (mk (slow 5)) then 1 else 0

def alone (a: Nat): Nat := if h: Same (slow a) (mk (slow a)) (mk (slow a)) then 1 else 0

def aloneClosed (a: Nat): Nat := if h: Apart (slow 5) (slow 6) (mk (slow 5)) then 1 else a

def cheap (t: Tag (slow 5)): Nat := if h: Same (slow 5) t t then 1 else 0

def cheapJoined (b: Nat) (t: Tag (slow 5)): Nat := if h: b = 1 ∧ Same (slow 5) t (mk (slow 5)) then 1 else 0

def cheapStuck (b: Nat) (t: Tag (slow b)): Nat := if h: b = 1 ∧ Same (slow b) t (MkTag 4) then 1 else 0

def unnamed (a b: Nat): Nat := if b = 1 ∧ Same (slow a) (mk (slow a)) (mk (slow a)) then 1 else 0
