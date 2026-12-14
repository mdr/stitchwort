-- expect-error: E-REFL
-- accept/guard-refinement-proof-taken.sw with data in the proof's place:
-- `t n`, a `Tag (p n)`, would have to be a `Tag b` once `p n` is
-- generalised. Data is never taken out as a variable, since what the arms
-- prove would no longer be about it, so the guard splits unrefined and
-- `weight (p n) (t n)` doesn't compute.
type Tag: Bool → Type = | MkTag (b: Bool): Tag b

def weight (b: Bool) (t: Tag b): Nat := match b with | True => 1 | False => 2

theorem weightPositive ∀ (p: Nat → Bool) (t: ∀ (k: Nat) => Tag (p k)) (n: Nat):
    1 <= weight (p n) (t n) :=
  match n with
    | n if p n => byComputing
    | n => byComputing
