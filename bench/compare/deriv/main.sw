-- Lean's deriv benchmark (tests/compile_bench/deriv.lean): differentiate x^x
-- N times, simplifying as it goes, and print the size of each derivative. The
-- argument is N (default 10).
--
-- `pown`, `add` and `mul` are `Partial`, as they are `partial def` in Lean's
-- program: `add` and `mul` call themselves on rearranged expressions, so no
-- simple measure shrinks.
import Std (Fail, IO, Int, Nat)

type Expr =
  | Val (value: Int)
  | Var (name: Text)
  | Add (left: Expr) (right: Expr)
  | Mul (left: Expr) (right: Expr)
  | Pow (base: Expr) (exponent: Expr)
  | Ln (argument: Expr)

def pown (a n: Int): {Partial} Int :=
  if n == 0 then 1
  else if n == 1 then a
  else
    let b := pown a (n / 2)
    b * b * (if n % 2 == 0 then 1 else a)

def Expr.add: Expr → Expr → {Partial} Expr
  | Val n, Val m => Val (n + m)
  | Val 0, f => f
  | f, Val 0 => f
  | f, Val n => Expr.add (Val n) f
  | Val n, Add (Val m) f => Expr.add (Val (n + m)) f
  | f, Add (Val n) g => Expr.add (Val n) (Expr.add f g)
  | Add f g, h => Expr.add f (Expr.add g h)
  | f, g => Add f g

def Expr.mul: Expr → Expr → {Partial} Expr
  | Val n, Val m => Val (n * m)
  | Val 0, _ => Val 0
  | _, Val 0 => Val 0
  | Val 1, f => f
  | f, Val 1 => f
  | f, Val n => Expr.mul (Val n) f
  | Val n, Mul (Val m) f => Expr.mul (Val (n * m)) f
  | f, Mul (Val n) g => Expr.mul (Val n) (Expr.mul f g)
  | Mul f g, h => Expr.mul f (Expr.mul g h)
  | f, g => Mul f g

def Expr.pow: Expr → Expr → {Partial} Expr
  | Val m, Val n => Val (pown m n)
  | _, Val 0 => Val 1
  | f, Val 1 => f
  | Val 0, _ => Val 0
  | f, g => Pow f g

def Expr.ln: Expr → Expr
  | Val 1 => Val 0
  | f => Ln f

--| The derivative with respect to `x`.
@[noReceiver]
def Expr.derivative (x: Text): Expr → {Partial} Expr
  | Val _ => Val 0
  | Var y => if x == y then Val 1 else Val 0
  | Add f g => Expr.add (Expr.derivative x f) (Expr.derivative x g)
  | Mul f g => Expr.add (Expr.mul f (Expr.derivative x g)) (Expr.mul g (Expr.derivative x f))
  | Pow f g =>
    Expr.mul
      (Expr.pow f g)
      (Expr.add
        (Expr.mul (Expr.mul g (Expr.derivative x f)) (Expr.pow f (Val (-1))))
        (Expr.mul (Expr.ln f) (Expr.derivative x g)))
  | Ln f => Expr.mul (Expr.derivative x f) (Expr.pow f (Val (-1)))

def Expr.count: Expr → Nat
  | Val _ => 1
  | Var _ => 1
  | Add f g => Expr.count f + Expr.count g
  | Mul f g => Expr.count f + Expr.count g
  | Pow f g => Expr.count f + Expr.count g
  | Ln f => Expr.count f

--| Derives `expression` `remaining` times, printing each derivative's size.
--| `done` counts the derivatives taken so far.
def nest (done: Nat) (expression: Expr): Nat → {IO, Partial} ()
  | Zero => ()
  | Succ remaining =>
    let next := Expr.derivative "x" expression
    IO.print "${done + 1} count: ${Expr.count next}"
    nest (done + 1) next remaining

def main(): {IO, Fail, Partial} () :=
  let steps := match IO.args() with
    | [] => 10
    | [text] => Fail.need text.toNat "expected no arguments, or a count"
    | _ => Fail.fail "expected no arguments, or a count"
  let x := Var "x"
  nest 0 (Expr.pow x x) steps
