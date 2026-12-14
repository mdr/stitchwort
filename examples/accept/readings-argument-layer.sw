-- `.read` goes through layers, but stops at the layer that is wanted; as an
-- argument: `h.read` here wants the intermediate test fact
-- `(b == a) = False` (the parameter's dictionary is still unknown when the
-- argument is read, so `.read` is its first layer alone), and where the
-- parameter's type is known, the first layer that has it. With no type
-- expected (a `rewrite` rule) it is the first layer alone.
import Std (Bool, DecEq, List, Nat)

theorem soundFalseArgument ∀ (xs: List Nat) (a b: Nat) (s: xs.find (o => o != a) = Some b): b ≠ a :=
  match xs.findSome _ b s with | (h, _) => DecEq.soundFalse b a h.read

def needsAbsent (x: Nat) (xs: List Nat) (absent: x ∉ xs): Nat := x

def needsDecision (x: Nat) (xs: List Nat) (fact: (List.decMem x xs).holds = False): Nat := x

theorem wholeReading ∀ (a: Bool) (x: Nat) (xs: List Nat) (h: (a && x ∉ xs) = True): needsAbsent x xs h.right.read = x :=
  byComputing

theorem firstLayer ∀ (a: Bool) (x: Nat) (xs: List Nat) (h: (a && x ∉ xs) = True): needsDecision x xs h.right.read = x :=
  byComputing

theorem ruleIsFirstLayer ∀ (a: Bool) (x: Nat) (xs: List Nat) (h: (a && x ∉ xs) = True): ¬(x ∈ xs) :=
  let Both _ notFound := h
  member => Bool.falseNotTrue (rewrite <- notFound.read then member)
