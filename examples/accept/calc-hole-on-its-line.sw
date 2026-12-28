-- An argument `_` may start a line of a `calc` step's proof, right of the
-- steps: only a `_` in the steps' column starts the next step (SW-3689).
-- The comments keep the arguments on lines of their own when formatted.
import Std (Eq, Nat)

theorem carried ∀ (a b: Nat) (h: a = b): a = b := h

theorem lined ∀ (a b: Nat) (h: a = b): a = b := calc a
  _ = b := carried -- from
    _ -- to
      _ -- because
        h

-- In a proof below its `:=`, in brackets, and in an inner `calc`.
theorem further ∀ (a b c: Nat) (ab: a = b) (bc: b = c): a = c := calc a
  _ = b := calc a
    _ = b := (carried -- from
        _ -- to
          b) ab
  _ = c := carried -- from
    _ -- to
      _ -- because
        bc
