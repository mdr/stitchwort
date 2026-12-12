--| Instances along an `Iso`. Handy for giving a record the structure of a
--| type that already has it: a `Point = { x: Rat, y: Rat }` is `(Rat, Rat)`
--| renamed, as its generated `Point.iso` says, so `Add.transport`,
--| `Sub.transport` and `Neg.transport` (here) and `VectorSpace.transport`
--| (`Ring/VectorSpace.sw`, where the interface is declared) carry the pair's
--| instances across in one line each.
-- (docs/proposals/multi-parameter-interfaces.md §6; SW-6266.) The type and
-- `Iso.flipped` are in the core (`core/Equality.sw`), since every record's
-- `T.iso` is one (docs/proposals/iso-transport.md §2, D4016).

--| A type is isomorphic to itself, by the identity.
def Iso.refl: Iso a a := { to = x => x, from = x => x, fromTo = x => byComputing, toFrom = x => byComputing }

--| Two isomorphisms in a row: first `first`, then `second`.
def Iso.then (first: Iso a b) (second: Iso b c): Iso a c := {
  to = x => second.to (first.to x),
  from = z => first.from (second.from z),
  fromTo = x =>
    calc first.from (second.from (second.to (first.to x)))
      _ = first.from (first.to x) := Eq.cong (y => first.from y) (second.fromTo (first.to x))
      _ = x := first.fromTo x,
  toFrom = z =>
    calc second.to (first.to (first.from (second.from z)))
      _ = second.to (second.from z) := Eq.cong (y => second.to y) (first.toFrom (second.from z))
      _ = z := second.toFrom z
}

--| An isomorphism on pairs, from one on each half: `Iso.both first second`
--| carries `(x, y)` to `(first.to x, second.to y)` and back each half along
--| its own isomorphism.
def Iso.both (first: Iso a c) (second: Iso b d): Iso (a, b) (c, d) := {
  to = p => (first.to p.fst, second.to p.snd),
  from = q => (first.from q.fst, second.from q.snd),
  fromTo = p => Eq.cong2 (x y => (x, y)) (first.fromTo p.fst) (second.fromTo p.snd),
  toFrom = q => Eq.cong2 (u v => (u, v)) (first.toFrom q.fst) (second.toFrom q.snd)
}

--| A triple's halves grouped the other way: `Iso.assocPair` carries
--| `((x, y), z)` to `(x, (y, z))` and back, losing nothing, so a triple
--| nested one way can be used where the other grouping is wanted.
def Iso.assocPair: Iso ((a, b), c) (a, (b, c)) := {
  to = t => (t.fst.fst, (t.fst.snd, t.snd)),
  from = t => ((t.fst, t.snd.fst), t.snd.snd),
  fromTo = t => byComputing,
  toFrom = t => byComputing
}

--| `Add` on `a` from `Add` on `b` along an isomorphism: zero and `+` are
--| the other side's, done there (`x + y = from (to x + to y)`). The laws
--| hold because each is the other side's law with the round trips removed.
def Add.transport (iso: Iso a b) [auto add: Add b]: Add a := {
  zero = iso.from Add.zero,
  add = x y => iso.from (Add.add (iso.to x) (iso.to y)),
  zeroAdd = x =>
    calc iso.from (Add.add (iso.to (iso.from Add.zero)) (iso.to x))
      _ = iso.from (Add.add Add.zero (iso.to x)) := Eq.cong (t => iso.from (Add.add t (iso.to x))) (iso.toFrom Add.zero)
      _ = iso.from (iso.to x) := Eq.cong (t => iso.from t) (Add.zeroAdd (iso.to x))
      _ = x := iso.fromTo x,
  assoc = x y z =>
    calc iso.from (Add.add (iso.to (iso.from (Add.add (iso.to x) (iso.to y)))) (iso.to z))
      _ = iso.from (Add.add (Add.add (iso.to x) (iso.to y)) (iso.to z)) :=
        Eq.cong (t => iso.from (Add.add t (iso.to z))) (iso.toFrom (Add.add (iso.to x) (iso.to y)))
      _ = iso.from (Add.add (iso.to x) (Add.add (iso.to y) (iso.to z))) :=
        Eq.cong (t => iso.from t) (Add.assoc (iso.to x) (iso.to y) (iso.to z))
      _ = iso.from (Add.add (iso.to x) (iso.to (iso.from (Add.add (iso.to y) (iso.to z))))) :=
        Eq.cong (t => iso.from (Add.add (iso.to x) t)) (iso.toFrom (Add.add (iso.to y) (iso.to z))).flipped,
  comm = x y => Eq.cong (t => iso.from t) (Add.comm (iso.to x) (iso.to y))
}

--| `Sub` on `a` from `Sub` on `b`: `x - y = from (to x - to y)`, with `+`
--| from `Add.transport`.
def Sub.transport (iso: Iso a b) [auto sub: Sub b]: Sub a := {
  add = Add.transport iso,
  sub = x y => iso.from (Sub.sub (iso.to x) (iso.to y)),
  addSub = x y =>
    calc iso.from (Sub.sub (iso.to (iso.from (Add.add (iso.to x) (iso.to y)))) (iso.to y))
      _ = iso.from (Sub.sub (Add.add (iso.to x) (iso.to y)) (iso.to y)) :=
        Eq.cong (t => iso.from (Sub.sub t (iso.to y))) (iso.toFrom (Add.add (iso.to x) (iso.to y)))
      _ = iso.from (iso.to x) := Eq.cong (t => iso.from t) (Sub.addSub (iso.to x) (iso.to y))
      _ = x := iso.fromTo x
}

--| `Neg` on `a` from `Neg` on `b`: `-x = from (-to x)`, with `-` and `+`
--| from `Sub.transport` and `Add.transport`.
def Neg.transport (iso: Iso a b) [auto neg: Neg b]: Neg a := {
  sub = Sub.transport iso,
  neg = x => iso.from (Neg.neg (iso.to x)),
  addNeg = x =>
    calc iso.from (Add.add (iso.to x) (iso.to (iso.from (Neg.neg (iso.to x)))))
      _ = iso.from (Add.add (iso.to x) (Neg.neg (iso.to x))) :=
        Eq.cong (t => iso.from (Add.add (iso.to x) t)) (iso.toFrom (Neg.neg (iso.to x)))
      _ = iso.from Add.zero := Eq.cong (t => iso.from t) (Neg.addNeg (iso.to x))
}

--| Swapping a pair's halves, for the tests below.
def Iso.swapPair: Iso (Nat, Nat) (Nat, Nat) :=
  { to = p => (p.snd, p.fst), from = p => (p.snd, p.fst), fromTo = p => byComputing, toFrom = p => byComputing }

test "composing with refl changes nothing, flipping swaps the directions" :=
  (Iso.then Iso.swapPair Iso.refl).to (1, 2) == (2, 1) ∧ Iso.swapPair.flipped.from (1, 2) == (2, 1)

test "Add.transport along a swap adds componentwise" :=
  let swapped: Add (Nat, Nat) := Add.transport Iso.swapPair
  swapped.add (1, 2) (3, 4) == (4, 6)

test "Iso.both maps each half along its own iso" :=
  let both: Iso ((Nat, Nat), Nat) ((Nat, Nat), Nat) := Iso.both Iso.swapPair Iso.refl
  both.to ((1, 2), 3) == ((2, 1), 3) ∧ both.from ((2, 1), 3) == ((1, 2), 3)

test "Iso.assocPair regroups a triple both ways" :=
  Iso.assocPair.to ((1, 2), 3) == (1, (2, 3)) ∧ Iso.assocPair.from (1, (2, 3)) == ((1, 2), 3)
