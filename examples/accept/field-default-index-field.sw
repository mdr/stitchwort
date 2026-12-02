-- A constructor with a defaulted field, built by name, whose implicit field
-- `n` only its result type `Tower (Succ n)` mentions: no later field's type
-- does. The result's index still sees `n`'s value (SW-5481: it once read an
-- unused placeholder there, and the mismatch message panicked).

type Tower: Nat → Type =
  | Ground { name: Text := "ground" }: Tower 0
  | Floor [n: Nat] [m: Nat] { below: Tower m, name: Text := "floor" }: Tower (Succ n)

def floor: Tower 1 := Floor { below = Ground {} }

def nameOf (tower: Tower n): Text := tower.name

test "the default fills in" := nameOf floor == "floor"
