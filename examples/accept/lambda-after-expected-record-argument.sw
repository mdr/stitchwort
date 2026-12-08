-- A lemma whose conclusion is a call (`b.Keeps h`), given its record
-- argument as `_` and a lambda, where the goal is the same call of a record
-- literal. Computed, the two meet `?b.get x` against what the literal's
-- `get` computes to, which says nothing about `?b`; compared as written,
-- the arguments say `?b` is the literal before the lambda is checked. Checked
-- with `?b` unknown, the `match` inside the lambda couldn't refine `got`'s
-- type by `s`, and `?b` was left unsolved (SW-6253; the constraint solver's
-- `lawfulOfPermits _ _ (…)`).
import Std (Option)

type Box = { size: Nat, get: Nat → Option Nat }

def Box.Keeps (b: Box) (h: Nat → Bool): Prop := ∀ (x y: Nat) => h x = True → b.get x = Some y → Some y = b.get x

theorem keepsOf ∀ (b: Box) (h: Nat → Bool)
    (each: ∀ (x y: Nat) => h x = True → b.get x = Some y → Some y = b.get x):
    b.Keeps h :=
  each

type Rule = { admits: Nat → Bool }

def small: Rule := { admits = x => x <= 5 }

def pick (x: Nat): Option Nat := if x == 3 then None else Some x

theorem keeps: ({ size = 2, get = x => pick x }: Box).Keeps small.admits := keepsOf _ _ (x y held got =>
  let checked: (x <= 5) = True := held
  match s: pick x with
    | Some v =>
      let same: Some v = Some y := got
      same.flipped)
