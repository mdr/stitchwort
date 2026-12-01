-- expect-warning: L-BOUNDED-FORALL
-- `∀ (x: T) => x ∈ c → P` is `∀ (x ∈ c) => P`, and `∃ (x: T) => x ∈ c ∧ P` is
-- `∃ (x ∈ c) => P`: the premise comes straight after its variable and `c`
-- doesn't mention it, and the goal prints it that way. The lint
-- `bounded-forall` (a hint) says so, and its fix writes it, as the same term.
-- Where the written `T` is not what `c`'s elements have (an alias here), the
-- fix keeps it: `((x: T) ∈ c)`, as it does where `c`'s element type is still
-- to be inferred (a bare `Set.empty`, which once panicked the checker,
-- SW-5418). Only the last binder of a `∀` can have its premise after it.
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

def emptySet: Prop := ∀ (y: Nat) => y ∈ Set.empty → y = y

theorem emptySetInProof ∀ (xs: List Nat): xs = xs :=
  let nothing: ∀ (y: Nat) => y ∈ Set.empty → y ∈ [] := y contained => cases
  byComputing

def f (n: Nat): Prop := n = n

def g (n: Nat): Nat := n

def h (n: Nat): Nat := n

def nestedBrackets (xs: List Nat): Prop := ∀ (x: Nat) => x ∈ xs → f (g (h x))

def emptyList: Prop := ∀ (y: Nat) => y ∈ [] → y = y
