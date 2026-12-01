import Std (Exists, Nat)
import Std.Exists (Witness)

-- `∀ (n: Nat) => P` says `P` for every `n`. It's another way to write the
-- function type `(n: Nat) -> P`. `forall` is the same, spelled in ASCII.
-- A theorem's own variables go before the colon, as here.
theorem zeroPlus ∀ (n: Nat): 0 + n = n := byComputing

-- A hypothesis about every value: `all 1` is a proof of `p 1`.
theorem atOneAndTwo ∀ (p: Nat -> Prop) (all: ∀ (n: Nat) => p n): p 1 ∧ p 2 := Both (all 1) (all 2)

-- Several parameters go together.
theorem swap: ∀ (a b: Nat) => a + b = b + a := a => b => arithmetic

-- The statement runs to the end, so the `->` here is "if" inside the
-- "for all": every positive number is at least one.
theorem atLeastOne: ∀ (n: Nat) => n > 0 -> n >= 1 := n => positive => arithmetic

-- `∀` and `∃` together: every number has a successor.
theorem successor ∀ (n: Nat): ∃ (m: Nat) => m = n + 1 := Witness (n + 1) byComputing

-- A binder can name a collection instead of a type: "for every `x` in
-- `xs`". It's short for `∀ (x: _) => x ∈ xs → …`, so the proof takes the
-- element and the proof that it's in the list.
theorem inBoth ∀ (xs: List Nat): ∀ (x ∈ xs) => x ∈ [0, ..xs] := x inXs => Inr inXs

-- `∃` too: some number in the list is big. The proof is a tuple of the
-- number, where it is in the list, and why it's big.
theorem someBig: ∃ (n ∈ [4, 9]) => n ≥ 5 := (9, Inr (Inl byComputing), arithmetic)

-- Goals and messages show these statements with `∀`, whichever way they
-- were written: put `?` in place of a proof to see one.
