-- Fast exponentiation and polynomial multiplication written once over
-- `Semiring`, run at `Int`, the integers modulo a prime and 2 by 2 matrices of
-- those, then a sort of records by their derived `Ord`. The argument is the
-- number of rounds (default 6000); there are 100 records for each round.
--
-- The line `fib` is Fibonacci number 1000000 modulo the prime, as a power of
-- the matrix [[1, 1], [1, 0]].
import Std (Array, Fail, IO, Int, List, Nat)

interface Semiring (a: Type) = {
  zero: a,
  one: a,
  plus: a → a → a,
  times: a → a → a
}

instance intSemiring: Semiring Int := { zero = 0, one = 1, plus = Int.add, times = Int.mul }

def prime: Nat := 1000000007

--| A number modulo `prime`.
type Residue = { value: Nat }

instance Residue.instSemiring: Semiring Residue := {
  zero = { value = 0 },
  one = { value = 1 },
  plus = x y => { value = (x.value + y.value) % prime },
  times = x y => { value = x.value * y.value % prime }
}

--| The 2 by 2 matrix with rows `a b` and `c d`.
type Matrix (x: Type) = { a: x, b: x, c: x, d: x }

instance Matrix.instSemiring [auto ring: Semiring x]: Semiring (Matrix x) := {
  zero = { a = ring.zero, b = ring.zero, c = ring.zero, d = ring.zero },
  one = { a = ring.one, b = ring.zero, c = ring.zero, d = ring.one },
  plus = m n => { a = ring.plus m.a n.a, b = ring.plus m.b n.b, c = ring.plus m.c n.c, d = ring.plus m.d n.d },
  times = m n =>
    {
      a = ring.plus (ring.times m.a n.a) (ring.times m.b n.c),
      b = ring.plus (ring.times m.a n.b) (ring.times m.b n.d),
      c = ring.plus (ring.times m.c n.a) (ring.times m.d n.c),
      d = ring.plus (ring.times m.c n.b) (ring.times m.d n.d)
    }
}

--| `x` to the power `n`, by repeated squaring.
def power [auto ring: Semiring a] (x: a) (n: Nat): a
    decreasing n
:=
  if n == 0 then ring.one
  else
    let half := power x (n / 2)
    let square := ring.times half half
    if n % 2 == 0 then square else ring.times x square

--| The coefficients of the product of two polynomials, lowest degree first.
def polyMul [auto ring: Semiring a] (p q: Array a): Array a :=
  (0 ..< p.size).foldLeft (Array.replicate (p.size + q.size - 1) ring.zero) (product i =>
    (0 ..< q.size).foldLeft product (product j =>
      product.modify (i + j) (sum => ring.plus sum (ring.times (p.getOr i ring.zero) (q.getOr j ring.zero)))))

--| One round: the sum of the coefficients of a product of two polynomials of 32
--| terms made by `element`, cubed.
def work [auto ring: Semiring a] (element: Nat → a) (round: Nat): a :=
  let p := Array.tabulate 32 (i => element (i + round))
  let q := Array.tabulate 32 (i => element (3 * i + 2 * round + 1))
  power ((polyMul p q).foldLeft ring.zero ring.plus) 3

def smallInt (n: Nat): Int := (n % 19).toInt - 9

def residue (n: Nat): Residue := { value = n % prime }

def matrix (n: Nat): Matrix Residue := { a = residue n, b = residue 1, c = residue 1, d = residue 0 }

type Totals = { ints: Int, residues: Residue, matrices: Matrix Residue }

def Totals.add (totals: Totals) (round: Nat): Totals := {
  ints = totals.ints + work smallInt round,
  residues = Semiring.plus totals.residues (work residue round),
  matrices = Semiring.plus totals.matrices (work matrix round)
}

def fibonacci (n: Nat): Nat :=
  (power ({ a = residue 1, b = residue 1, c = residue 1, d = residue 0 }: Matrix Residue) n).b.value

-- The fields are compared in this order.
type Player = { level: Nat, score: Nat, serial: Nat }

def nextDraw (seed: Nat): Nat := seed * 48271 % 2147483647

--| `left` more players, numbered from `serial`, put in front of `found`.
def players (seed serial: Nat) (found: List Player): Nat → List Player
  | Zero => found
  | Succ left =>
    let draw := nextDraw seed
    let player: Player := { level = draw % 10, score = draw / 10 % 1000, serial }
    players draw (serial + 1) [player, ..found] left

def checksum (sorted: List Player): Nat := sorted.foldLeft 0 (sum player => (sum * 31 + player.serial) % prime)

def main(): {IO, Fail} () :=
  let rounds := match IO.args() with
    | [] => 6000
    | [text] => Fail.need text.toNat "expected no arguments, or a number of rounds"
    | _ => Fail.fail "expected no arguments, or a number of rounds"
  let start: Totals := { ints = 0, residues = Semiring.zero, matrices = Semiring.zero }
  let totals := (0 ..< rounds).foldLeft start Totals.add
  IO.print "ints ${totals.ints}"
  IO.print "residues ${totals.residues.value}"
  let m := totals.matrices
  IO.print "matrices ${m.a.value} ${m.b.value} ${m.c.value} ${m.d.value}"
  IO.print "fib ${fibonacci 1000000}"
  IO.print "sorted ${checksum (players 42 0 [] (100 * rounds)).sort}"
