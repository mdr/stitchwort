-- A `rewrite` in a goal too large to read back unfolded, where the large
-- part is a glued call added by `Nat`'s native `+`: `spread a` computes to
-- over 2,000,000 parts. The goal is searched as written, which needs the
-- sum to read back as `… + spread a`; it used to hold what `spread a`
-- computes to instead, so even the as-written read-back ran out
-- (E-RESOURCE; SW-6006, SW-6017). `slow` makes the near misses
-- `slow a * slow b` and `slow c * slow b` take computing to tell apart from
-- the rule's left side.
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

def slow (x: Nat): Nat := (0 ..< 50).foldLeft x (acc _ => acc)

theorem nearMiss ∀ (a b c d r: Nat)
    (product: ∀ (p: Nat) => slow p * slow b = r):
    slow a * slow b + slow c * slow b + slow d * slow b + spread a = slow a * slow b + slow c * slow b + r + spread a :=
  rewrite product d
