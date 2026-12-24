-- expect-error: E-UNSOLVED
-- A `_` for the second of two proofs, whose statement is a variable or a
-- definition that doesn't compute: the error says what a `?` there does, as
-- for any other proof written `_`.
namespace Example

theorem known ∀ (p q: Prop) (first: p) (second: q): p ∧ q := (first, _)

theorem implied ∀ (p q: Prop) (first: p): p ∧ (q → q) := (first, _)

def pair (n: Nat): (Nat, Nat) := (n, _)
