-- A name that `List a` or a row binds automatically may also be given to a
-- function as an argument in the same signature.
@[allow "fold"]
def size [a: Type] (xs: List a): Nat := match xs with
  | [] => 0
  | [_, ..rest] => size rest + 1

def sizeAt (a: Type) (xs: List a): Nat := size xs

def uses (_f: () -> {e} Nat): Nat := 1

theorem byName ∀ (x: a): size [a := a] [x] = 1 := byComputing

theorem byPosition ∀ (x: a): sizeAt a [x] = 1 := byComputing

theorem inTuple ∀ (x: a) (y: b): size [a := (a, b)] [(x, y)] = 1 := byComputing

def short (xs: List a) (_atMostThree: size [a := a] xs ≤ 3): Nat := size xs

def runOnce (f: () -> {e} Nat) (_once: uses [e := e] f = 1): {e} Nat := f ()

-- The row may still be a partial one, as it may without the argument.
def partly (n: Nat): {Partial} Nat := runOnce (() => n) byComputing

test "called" := short [1, 2] byComputing == 2
