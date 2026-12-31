-- As rewrite-beside-too-large.sw, but the rule is stated with a method of an
-- interface (`heightOf badge`), where the goal shows what the method is in the
-- instance (`Badge.tall badge`), as a definition for that one type calls it.
-- The rule's left side is opened one step to be found there. (docs/syntax.md,
-- "Rewriting", "Finding occurrences".)
import Std (Nat)

def mixing: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => mixing rounds ((n * 31 + n / 7) % 65536)

def digest (token: Nat): Nat := mixing 64 token

def digits: (n: Nat) → Nat
  | Zero => 0
  | Succ n => digits n + 1

interface Measured (a: Type) = { height: a → Nat }

def heightOf [auto measured: Measured a] (value: a): Nat := measured.height value

type Badge = { code: Nat, colour: Nat }

def Badge.tall (badge: Badge): Nat := digits badge.code

instance Badge.measured: Measured Badge := { height = Badge.tall }

def shelf (badge: Badge): Nat := badge.tall * 2

theorem insideCall ∀ (token: Nat) (badge: Badge) (p: Nat → Nat → Prop)
    (same: heightOf badge = 3) (h: p (digest token) 6):
    p (digest token) (shelf badge) :=
  rewrite same then h

theorem shown ∀ (token: Nat) (badge: Badge) (p: Nat → Nat → Prop)
    (same: heightOf badge = 3) (h: p (digest token) 3):
    p (digest token) badge.tall :=
  rewrite same then h
