-- expect-warning: L-BOUNDED-FORALL
-- `∀ (x: T) => x ∈ c → P` is `∀ (x ∈ c) => P`, and `∃ (x: T) => x ∈ c ∧ P` is
-- `∃ (x ∈ c) => P`: the premise comes straight after its variable and `c`
-- doesn't mention it, and the goal prints it that way. The lint
-- `bounded-forall` (a hint) says so, and its fix writes it, as the same term.
-- Where the written `T` is not what `c`'s elements have (an alias here), the
-- fix keeps it: `((x: T) ∈ c)`. Only the last binder of a `∀` can have its
-- premise after it.
import Std (List, Nat, Set)

def Id: Type := Nat

def everyList (xs: List Nat): Prop := ∀ (x: Nat) => x ∈ xs → x = x

def everyBare (xs: List Nat): Prop := ∀ x => x ∈ xs → x = x

def everySet (s: Set Nat): Prop := ∀ (x: Nat) => x ∈ s → x = x

def afterAnother (xs: List Nat): Prop := ∀ (n x: Nat) => x ∈ xs → n = n

def kept (xs: List Id): Prop := ∀ (x: Nat) => x ∈ xs → x = x

def someList (xs: List Nat): Prop := ∃ (x: Nat) => x ∈ xs ∧ x = x

def hasLarge (xs: List Nat): Prop := ∃ (x: Nat) => x ∈ xs ∧ x > 10

def nested (xs ys: List Nat): Prop := ∀ (x: Nat) => x ∈ xs → ∀ (y: Nat) => y ∈ ys → x = y

def inBody (xs: List Nat): Prop :=
  let all := ∀ (x: Nat) => x ∈ xs → x = x
  all

theorem inProof ∀ (xs: List Nat): xs = xs :=
  let every: ∀ (x: Nat) => x ∈ xs → x = x := x member => byComputing
  byComputing
