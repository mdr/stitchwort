-- A type computed by a `match` in a body: instance search later in the
-- same body sees the type it computes (`Add Nat` for `x + 1`).
def width: Nat :=
  let fieldType: Nat → Type := match
    | Zero => Nat
    | Succ _ => Bool
  let x: fieldType 0 := 5
  let y: fieldType 0 := x + 1
  y
