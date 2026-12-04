-- A sum that `Nat`'s native `+` leaves stuck keeps a glued call added to
-- it as the call: the goal shows `r + spread a`, as written, where it used
-- to show `…`, since the sum held what `spread a` computes to (over
-- 2,000,000 parts; SW-6017). R4 still takes `spread a`'s leading `Succ` out
-- of the sum when it is compared.
def spread (y: Nat): Nat :=
  let a0 := y + 1
  let a1 := a0 * a0
  let a2 := a1 * a1
  let a3 := a2 * a2
  let a4 := a3 * a3
  let a5 := a4 * a4
  let a6 := a5 * a5
  let a7 := a6 * a6
  let a8 := a7 * a7
  let a9 := a8 * a8
  let a10 := a9 * a9
  let a11 := a10 * a10
  let a12 := a11 * a11
  let a13 := a12 * a12
  let a14 := a13 * a13
  let a15 := a14 * a14
  let a16 := a15 * a15
  let a17 := a16 * a16
  let a18 := a17 * a17
  let a19 := a18 * a18
  let a20 := a19 * a19
  let a21 := a20 * a20
  let a22 := a21 * a21
  a22

theorem keeps ∀ (a r: Nat): r + spread a = r := ?

theorem keepsLeft ∀ (a r: Nat): spread a + r = r := ?
