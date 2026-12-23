-- A conjunction whose right side is stated under the left's proof.
type AndThen (p: Prop) (q: p → Prop): Prop =
  | BothThen (left: p) (right: q left)

theorem AndThen.first ∀ [p: Prop] [q: p → Prop] (h: AndThen p q): p := match h with | BothThen l r => l

-- What a statement would mean.
theorem inRange ∀ (xs: List Nat) (i x: Nat) (h: AndThen (i < xs.length) (inRange => xs.getLt i = x)): i < xs.length :=
  h.left

theorem value ∀ (xs: List Nat) (i x: Nat)
    (h: AndThen (i < xs.length) (inRange => xs.getLt i = x)):
    xs.getLt i [ok := h.left] = x :=
  h.right

-- `auto` doesn't look inside `h` for the bound: it is passed by name.
def use (xs: List Nat) (i x: Nat) (h: AndThen (i < xs.length) (inRange => xs.getLt i = x)): Nat :=
  xs.getLt i [ok := h.left]

def useMatched (xs: List Nat) (i x: Nat) (h: AndThen (i < xs.length) (inRange => xs.getLt i = x)): Nat := match h with
  | BothThen l r => xs.getLt i
