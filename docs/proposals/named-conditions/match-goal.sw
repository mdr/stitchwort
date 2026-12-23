-- Found on the way: after matching `h`, the goal still names `h.left`
-- through the constructor, and isn't seen to be the arm's `r`.
type AndThen (p: Prop) (q: p → Prop): Prop =
  | BothThen (left: p) (right: q left)

theorem value ∀ (xs: List Nat) (i x: Nat)
    (h: AndThen (i < xs.length) (inRange => xs.getLt i = x)):
    xs.getLt i [ok := h.left] = x :=
  match h with | BothThen l r => r
