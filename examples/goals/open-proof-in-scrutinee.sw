-- A `?` for a proof inside what a `match` looks at. The arms' facts mention
-- the call and so its proof, which holds the open goal: each gives its
-- goal, one inside another's argument too.
import Std (List, Nat)

def small (n: Nat) [auto ok: n ≤ 5]: Nat := n

def named (xs: List Nat) (a: Nat): Nat := match h: xs.getLt a [ok := ?] == 2 with
  | True => 0
  | False => 1

def withPattern (xs: List Nat) (a: Nat): Nat := match h: xs.getLt a [ok := ?] with
  | 0 => 0
  | Succ k => k

def insideAnother (xs ys: List Nat) (a x: Nat): Nat := match h: ys.getLt (xs.getLt a [ok := ?]) [ok := ?] == x with
  | True => small x [ok := ?]
  | False => 1

def nested (xs: List Nat) (a x: Nat): Nat := match h: xs.getLt a [ok := ?] == x with
  | True => 0
  | False =>
    match g: xs.getLt a [ok := ?] == 2 with
      | True => xs.getLt x [ok := ?]
      | False => 1
