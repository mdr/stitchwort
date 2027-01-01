-- The note says "add `.read` before applying it"; after that the same note
-- comes again, for the fact that `.read` gave. `.read.read` is accepted.
theorem once ∀ (a b: Nat) (same: a = b): (a != b) = False := apart => apart.read same

theorem twice ∀ (a b: Nat) (same: a = b): (a != b) = False := apart => apart.read.read same

theorem equal ∀ (a b: Nat) (checked: a == b): a = b := checked.read
