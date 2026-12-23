-- Fast exponentiation and polynomial multiplication written once over
-- `Semiring`, run at `Int`, the integers modulo a prime and 2 by 2 matrices of
-- those, then a sort of records by their derived `Ord`. The argument is the
-- number of rounds (default 6000); there are 100 records for each round.
--
-- Idioms: a type class extending `Add` and `Mul`, with instances, one of them
-- depending on another (lean-lang.org/doc/reference/latest/, "Type Classes");
-- `deriving Ord` ("Deriving Handlers"); `for` with `let mut` over an `Array`
-- ("Functors, Monads and do-Notation", "Arrays"); `List.mergeSort` ("Linked
-- Lists").

/-- Lean's core has no class of semirings outside its `grind` automation. -/
class Semiring (α : Type) extends Add α, Mul α where
  zero : α
  one : α

instance : Semiring Int where
  add := Int.add
  mul := Int.mul
  zero := 0
  one := 1

def prime : Nat := 1000000007

/-- A number modulo `prime`. -/
structure Residue where
  value : Nat

instance : Semiring Residue where
  add x y := ⟨(x.value + y.value) % prime⟩
  mul x y := ⟨x.value * y.value % prime⟩
  zero := ⟨0⟩
  one := ⟨1⟩

/-- The 2 by 2 matrix with rows `a b` and `c d`. -/
structure Matrix (α : Type) where
  a : α
  b : α
  c : α
  d : α

instance [Semiring α] : Semiring (Matrix α) where
  add m n := ⟨m.a + n.a, m.b + n.b, m.c + n.c, m.d + n.d⟩
  mul m n :=
    ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d,
     m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d⟩
  zero := ⟨Semiring.zero, Semiring.zero, Semiring.zero, Semiring.zero⟩
  one := ⟨Semiring.one, Semiring.zero, Semiring.zero, Semiring.one⟩

/-- `x` to the power `n`, by repeated squaring. -/
def power [Semiring α] (x : α) (n : Nat) : α :=
  if _h : n = 0 then Semiring.one
  else
    let half := power x (n / 2)
    let square := half * half
    if n % 2 == 0 then square else x * square
termination_by n

/-- The coefficients of the product of two polynomials, lowest degree first. -/
def polyMul [Semiring α] (p q : Array α) : Array α := Id.run do
  let mut product := Array.replicate (p.size + q.size - 1) (Semiring.zero : α)
  for hi : i in [0:p.size] do
    let x := p[i]'hi.upper
    for hj : j in [0:q.size] do
      let y := q[j]'hj.upper
      product := product.modify (i + j) (· + x * y)
  return product

/-- One round: the sum of the coefficients of a product of two polynomials of 32
terms made by `element`, cubed. -/
def work [Semiring α] (element : Nat → α) (round : Nat) : α :=
  let p := Array.ofFn (n := 32) fun i => element (i.val + round)
  let q := Array.ofFn (n := 32) fun i => element (3 * i.val + 2 * round + 1)
  power ((polyMul p q).foldl (· + ·) Semiring.zero) 3

def smallInt (n : Nat) : Int := Int.ofNat (n % 19) - 9

def residue (n : Nat) : Residue := ⟨n % prime⟩

def matrix (n : Nat) : Matrix Residue := ⟨residue n, residue 1, residue 1, residue 0⟩

def fibonacci (n : Nat) : Nat :=
  (power (⟨residue 1, residue 1, residue 1, residue 0⟩ : Matrix Residue) n).b.value

-- The fields are compared in this order.
structure Player where
  level : Nat
  score : Nat
  serial : Nat
  deriving Ord

def nextDraw (seed : Nat) : Nat := seed * 48271 % 2147483647

/-- `count` players, newest first. -/
def players (count : Nat) : List Player := Id.run do
  let mut seed := 42
  let mut found : List Player := []
  for serial in [0:count] do
    seed := nextDraw seed
    found := ⟨seed % 10, seed / 10 % 1000, serial⟩ :: found
  return found

def checksum (sorted : List Player) : Nat :=
  sorted.foldl (fun sum player => (sum * 31 + player.serial) % prime) 0

def main (args : List String) : IO Unit := do
  let rounds := match args with
    | [text] => text.toNat!
    | _ => 6000
  let mut ints : Int := 0
  let mut residues : Residue := Semiring.zero
  let mut matrices : Matrix Residue := Semiring.zero
  for round in [0:rounds] do
    ints := ints + work smallInt round
    residues := residues + work residue round
    matrices := matrices + work matrix round
  IO.println s!"ints {ints}"
  IO.println s!"residues {residues.value}"
  IO.println s!"matrices {matrices.a.value} {matrices.b.value} {matrices.c.value} {matrices.d.value}"
  IO.println s!"fib {fibonacci 1000000}"
  let sorted := (players (100 * rounds)).mergeSort fun x y => (compare x y).isLE
  IO.println s!"sorted {checksum sorted}"
