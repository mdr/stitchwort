--| The `Add`, `Sub`, `Neg` and `Mul` interfaces and their instances for
--| `Nat` and `Int`, and the congruence lemmas of `Int.add` and `Int.mul`.
-- Loaded with the core: `+`, `-` and `*` go through these dictionaries, so
-- they are checked before any program that adds two numbers
-- (docs/proposals/prelude-slim.md §2.1).

--| Things you can add, starting from zero, in any order (a commutative
--| monoid): what `+` means, for every type.
-- (docs/proposals/interfaces.md §6.3, §5.13)
interface Add (a: Type) = {
  zero: a,
  add: a → a → a,
  zeroAdd: ∀ (x: a) => add zero x = x,
  assoc: ∀ (x y z: a) => add (add x y) z = add x (add y z),
  comm: ∀ (x y: a) => add x y = add y x
}

--| Things you can subtract as well as add: what `-` means. The one law,
--| `(x + y) - y = x`, holds for subtraction that stops at zero (`Nat`) and
--| for subtraction with negatives (`Int`) alike; a type whose `-` breaks it
--| (a counter that saturates, set difference) keeps a named function.
-- (docs/proposals/subtraction.md §2 C; D3883)
interface Sub (a: Type) = {
  add: Add a,
  sub: a → a → a,
  addSub: ∀ (x y: a) => sub (Add.add x y) y = x
}

--| Things with negatives: what prefix `-` means. The law, `x + (-x) = 0`,
--| is what `Nat` can't have, so `Nat` has `Sub` and no `Neg`. With `Sub`'s
--| law it makes `x - y` the same as `x + (-y)`.
-- (docs/proposals/subtraction.md §2 C; D3883, D3885)
interface Neg (a: Type) = {
  sub: Sub a,
  neg: a → a,
  addNeg: ∀ (x: a) => Add.add x (neg x) = Add.zero
}

--| Things you can multiply, starting from one (a monoid; not commutative):
--| what `*` means.
interface Mul (a: Type) = {
  one: a,
  mul: a → a → a,
  oneMul: ∀ (x: a) => mul one x = x,
  mulOne: ∀ (x: a) => mul x one = x,
  assoc: ∀ (x y z: a) => mul (mul x y) z = mul x (mul y z)
}

-- The bootstrap phase ends here (D187): from now on `+`, `-`, `*`, `<` and `<=`
-- on `Nat` and `Int` mean these dictionaries' fields, which are the
-- operations above, so the terms are the same.
instance Nat.instAdd: Add Nat :=
  { zero = 0, add = Nat.add, zeroAdd = x => byComputing, assoc = Nat.addAssoc, comm = Nat.addComm }

instance Nat.instSub: Sub Nat := { add = Nat.instAdd, sub = Nat.sub, addSub = Nat.addSub }

instance Nat.instMul: Mul Nat :=
  { one = 1, mul = Nat.mul, oneMul = Nat.oneMul, mulOne = Nat.mulOne, assoc = Nat.mulAssoc }

instance Int.instAdd: Add Int :=
  { zero = OfNat 0, add = Int.add, zeroAdd = Int.zeroAdd, assoc = Int.addAssoc, comm = Int.addComm }

instance Int.instSub: Sub Int := { add = Int.instAdd, sub = Int.sub, addSub = Int.addSub }

instance Int.instNeg: Neg Int := { sub = Int.instSub, neg = Int.neg, addNeg = Int.addNeg }

instance Int.instMul: Mul Int :=
  { one = OfNat 1, mul = Int.mul, oneMul = Int.oneMul, mulOne = Int.mulOne, assoc = Int.mulAssoc }

--| Equal summands give equal sums.
theorem Int.addCong ∀ [a a2 b b2: Int] (p: a = a2) (q: b = b2): a + b = a2 + b2 := Eq.cong2 Int.add p q

--| Equal factors give equal products.
theorem Int.mulCong ∀ [a a2 b b2: Int] (p: a = a2) (q: b = b2): Int.mul a b = Int.mul a2 b2 := Eq.cong2 Int.mul p q

--| Pairs add componentwise, from `(0, 0)`: `(a, b) + (c, d) = (a + c, b + d)`.
--| Each law holds because it holds in both halves.
instance Pair.instAdd [auto first: Add a] [auto second: Add b]: Add (a, b) := {
  zero = (Add.zero, Add.zero),
  add = p q => (p.fst + q.fst, p.snd + q.snd),
  zeroAdd = p => Eq.cong2 MkPair (Add.zeroAdd p.fst) (Add.zeroAdd p.snd),
  assoc = p q r => Eq.cong2 MkPair (Add.assoc p.fst q.fst r.fst) (Add.assoc p.snd q.snd r.snd),
  comm = p q => Eq.cong2 MkPair (Add.comm p.fst q.fst) (Add.comm p.snd q.snd)
}

--| Pairs subtract componentwise: `(a, b) - (c, d) = (a - c, b - d)`.
instance Pair.instSub [auto first: Sub a] [auto second: Sub b]: Sub (a, b) := {
  add = Pair.instAdd,
  sub = p q => (p.fst - q.fst, p.snd - q.snd),
  addSub = p q => Eq.cong2 MkPair (Sub.addSub p.fst q.fst) (Sub.addSub p.snd q.snd)
}

--| Pairs negate componentwise: `-(a, b) = (-a, -b)`.
instance Pair.instNeg [auto first: Neg a] [auto second: Neg b]: Neg (a, b) := {
  sub = Pair.instSub,
  neg = p => (-p.fst, -p.snd),
  addNeg = p => Eq.cong2 MkPair (Neg.addNeg p.fst) (Neg.addNeg p.snd)
}
