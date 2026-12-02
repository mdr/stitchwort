-- No warning: an equation of two values of one constructor isn't taken apart
-- through a field whose type depends on an earlier one (`value: tag.carrier`),
-- since the case on it wouldn't type. Both theorems checked before the
-- search went through nested constructors, and still do.

import Std (Nat, Bool, Void)

type Tag = | TNat | TBool

def Tag.carrier: Tag -> Type
  | TNat => Nat
  | TBool => Bool

type Dyn = | MkDyn (tag: Tag) (value: tag.carrier)

theorem warned ∀ (n: Nat) (h: MkDyn TNat 1 = MkDyn TNat 2): n = n := match n with
  | Zero => byComputing
  | Succ _ => byComputing

theorem narrowed ∀ (n: Nat) (h: MkDyn TNat 1 = MkDyn TNat 2) (v: Void): n = n := match n with | Zero => byComputing
