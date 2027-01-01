type Reaches (edge: Nat → Nat → Prop): (from to: Nat) → Prop =
  | Directly (from to: Nat) (uses: edge from to): Reaches edge from to
  | Through (from middle to: Nat) (uses: edge from middle) (more: Reaches edge middle to): Reaches edge from to

theorem onward ∀ [edge: Nat → Nat → Prop] [a b c: Nat] (way: Reaches edge a b) (last: edge b c): Reaches edge a c :=
  match way with
    | Directly _ _ uses => Through _ _ _ uses (Directly _ _ last)
    | Through _ _ _ uses more => Through _ _ _ uses (onward more last)
