-- expect-error: E-NOT-EMPTY
-- `()` is refused where the checker can't tell that a type has no values. The
-- error says that there are some only where there surely are, and names the
-- proof of an equation that can't hold (SW-9216). Each such proof is in
-- accept/absurd-by-proof.sw.
import Std (Bool, Float, List, Nat, Void)

type Sealed = | Seal (never: Void)

type AtThree: Nat → Type = | At (never: Void): AtThree 3

type AtHalf: Float → Type = | Half: AtHalf 0.5

theorem ownSuccessor ∀ (n: Nat): n = Succ n → Void
  | ()

theorem ownTail ∀ (n: Nat) (xs: List Nat): xs = [n, ..xs] → Void
  | ()

theorem ownOpposite ∀ (b: Bool): b = not b → Void
  | ()

theorem anyTwo ∀ (n m: Nat): n = m → Void
  | ()

theorem itself ∀ (n: Nat): n = n → Void
  | ()

theorem below ∀ (n: Nat): n < n → Void
  | ()

theorem both ∀ (p q: Prop): p ∧ q → Void
  | ()

def ofAnyType (a: Type): a → Void
  | ()

def ofLists (a: Type): List a → Void
  | ()

def ofFunctions: (Nat → Nat) → Void
  | ()

def ofSealed: Sealed → Void
  | ()

def ofIndexed: AtThree 3 → Void
  | ()

def ofFloat: AtHalf (0.25 + 0.25) → Void
  | ()

def belowGuard (b: Bool) (v: (Nat, Sealed)): Nat := match v with
  | (n, _) if b => n
  | (_, ()) => 0
