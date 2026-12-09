-- A definition with a record around a `Quot.lift` in one branch of a
-- `match` (a wrapped lift leaf, docs/core.md, "The lift rule") still opens
-- by tree when its call is stuck on the `match`: two definitions written
-- alike are equal, and so are two calls that differ only in an argument
-- the body doesn't use. Only a bare lift leaf stops a definition opening
-- by tree (review SW-6376, finding 1).

import Std (Eq, Nat, Quot)

type Fn = { at: Nat → Nat }

def NatEq (a b: Nat): Prop := a = b

def wrapA (q: Quot Nat NatEq) (x: Nat): Fn := match x with
  | Zero => { at = Quot.lift [b := Nat → Nat] (b => y => b) (a b h => rewrite h) q }
  | Succ m => { at = y => m }

def wrapB (q: Quot Nat NatEq) (x: Nat): Fn := match x with
  | Zero => { at = Quot.lift [b := Nat → Nat] (b => y => b) (a b h => rewrite h) q }
  | Succ m => { at = y => m }

def wrapU (q: Quot Nat NatEq) (x u: Nat): Fn := match x with
  | Zero => { at = Quot.lift [b := Nat → Nat] (b => y => b) (a b h => rewrite h) q }
  | Succ m => { at = y => m }

theorem alike ∀ (q: Quot Nat NatEq) (x: Nat): wrapA q x = wrapB q x := byComputing

theorem unusedArgument ∀ (q: Quot Nat NatEq) (x: Nat): wrapU q x 1 = wrapU q x 2 := byComputing

theorem fieldsAlike ∀ (q: Quot Nat NatEq) (x: Nat): (wrapA q x).at = (wrapB q x).at := byComputing

theorem unified ∀ (q: Quot Nat NatEq) (x: Nat) (h: wrapA q x = wrapA q x): wrapB q x = wrapA q x := h
