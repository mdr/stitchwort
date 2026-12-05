-- expect-warning: L-SUBSET
-- `a ⊆ b` is `∀ (x ∈ a) => x ∈ b`, the same term (docs/proposals/set-operators.md
-- §2 P), so a bounded binder whose body is the same variable's membership in
-- another collection is written shorter with `⊆`. The lint `subset` (a hint)
-- says so, and its fix writes it, as the same term. It doesn't fire where the
-- body is more than that membership, where the variable appears in the other
-- side, or after another binder of the same `∀` (`∀ (x: T) => x ∈ a → x ∈ b`
-- is the long form `L-BOUNDED-FORALL` folds first).
import Std (List, Nat, Set, Map, Bag)

def listList (xs ys: List Nat): Prop := ∀ (x ∈ xs) => x ∈ ys

def listSet (xs: List Nat) (s: Set Nat): Prop := ∀ (x ∈ xs) => x ∈ s

def setList (s: Set Nat) (xs: List Nat): Prop := ∀ (k ∈ s) => k ∈ xs

def mapSet (m: Map Nat Nat) (s: Set Nat): Prop := ∀ (k ∈ m) => k ∈ s

def bagBag (a b: Bag Nat): Prop := ∀ (x ∈ a) => x ∈ b

def each (xs ys: List Nat): Prop := ∀ (x ∈ xs) => x ∈ ys

def consequent (xs ys: List Nat): Prop := ∀ (x ∈ xs) => x ∈ ys → x = x

def mentioned (xs: List Nat): Prop := ∀ (x ∈ xs) => x ∈ [x]

def chained (n: Nat) (xs ys: List Nat): Prop := ∀ (n: Nat) (x ∈ xs) => x ∈ ys

def short (xs ys: List Nat): Prop := xs ⊆ ys
