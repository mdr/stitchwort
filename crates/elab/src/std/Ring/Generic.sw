--| `algebra` at any type with a [`CommutativeRing`] instance: a side is
--| written as syntax over numbered atoms (`Ring.RExpr`), normalised by the
--| same `poly` as `Nat` and `Int` sides (std/Ring/Ring.sw), and
--| [`Ring.prove`] / [`Ring.proveWith`] say that two sides with the same
--| normal form are equal in every instance, for every value of the atoms.
--| The normal form's `Int` coefficients mean whole numbers of the type,
--| through its `ofNat` and negation (`Ring.castInt`).
-- (docs/proposals/ring-algebra.md §3, stage 1a)
-- The proof is std/Ring/Sound.sw's, lemma by lemma, with `Int`'s laws
-- replaced by the interface's and the derived facts in
-- std/Ring/CommutativeRing.sw.

import Ring.Env (MkEnv)
import Ring.NExpr (NAtom, NNum, NAdd, NMul, NSucc)
import Ring.RExpr (RAtom, RNat, RZero, ROne, RAdd, RMul, RNeg, RSub, RPow)
import Ring.REnv (MkREnv)
import Ring.Mono (MkMono)

-- Syntax and meaning

--| A quoted side of an equation in a commutative ring, as `algebra` reads
--| it. `RNat e` is a whole number of the type, `ofNat` of the `Nat` side
--| `e`; `RPow x k` is the type's `pow` with a number `k` as exponent. Each
--| node means what the instance's operation computes to, so a quoted side
--| converts with the side it quotes.
type Ring.RExpr: Type =
  | RAtom (i: Nat)
  | RNat (e: Ring.NExpr)
  | RZero
  | ROne
  | RAdd (x: Ring.RExpr) (y: Ring.RExpr)
  | RMul (x: Ring.RExpr) (y: Ring.RExpr)
  | RNeg (x: Ring.RExpr)
  | RSub (x: Ring.RExpr) (y: Ring.RExpr)
  | RPow (x: Ring.RExpr) (k: Nat)

--| The atoms' values: `Nat` atoms (under `RNat`) and atoms of the ring,
--| each numbered from 0 in its own list.
type Ring.REnv (a: Type) = | MkREnv (nats: List Nat) (atoms: List a)

--| The `i`th entry, or zero past the end.
@[tailrec]
def Ring.atIn [auto ring: CommutativeRing a]: (xs: List a) → (i: Nat) → a
  | [], _ => Add.zero
  | [x, .._], Zero => x
  | [_, ..xs], Succ i => Ring.atIn xs i

--| The list without its first entry (empty for an empty list).
def Ring.tailIn: (xs: List a) → List a
  | [] => []
  | [_, ..xs] => xs

--| The `Nat` side `e` with its atoms' values from `env`.
def Ring.REnv.natEval (env: Ring.REnv a) (e: Ring.NExpr): Nat := Ring.NExpr.eval (MkEnv (Ring.REnv.nats env) []) e

--| The value a quoted side stands for, with its atoms' values from `env`.
@[noReceiver]
def Ring.RExpr.eval [auto ring: CommutativeRing a] (env: Ring.REnv a): (expr: Ring.RExpr) → a
  | RAtom i => Ring.atIn (Ring.REnv.atoms env) i
  | RNat e => CommutativeRing.ofNat (Ring.REnv.natEval env e)
  | RZero => Add.zero
  | ROne => Mul.one
  | RAdd x y => Ring.RExpr.eval env x + Ring.RExpr.eval env y
  | RMul x y => Ring.RExpr.eval env x * Ring.RExpr.eval env y
  | RNeg x => -Ring.RExpr.eval env x
  | RSub x y => Ring.RExpr.eval env x - Ring.RExpr.eval env y
  | RPow x k => CommutativeRing.pow (Ring.RExpr.eval env x) k

--| Hypotheses for `algebra [h1, h2]`: each a pair of sides `MkPair l r` with `l = r`.
def Ring.RExpr.allHold [auto ring: CommutativeRing a] (env: Ring.REnv a):
    (pairs: List (Pair Ring.RExpr Ring.RExpr)) → Prop
  | [] => Unit
  | [MkPair l r, ..hs] => (Ring.RExpr.eval env l = Ring.RExpr.eval env r) ∧ (Ring.RExpr.allHold env hs)

--| The hypotheses' left sides added up.
def Ring.RExpr.lefts: (pairs: List (Pair Ring.RExpr Ring.RExpr)) → Ring.RExpr
  | [] => RZero
  | [MkPair l _, ..hs] => RAdd l (Ring.RExpr.lefts hs)

--| The hypotheses' right sides added up.
def Ring.RExpr.rights: (pairs: List (Pair Ring.RExpr Ring.RExpr)) → Ring.RExpr
  | [] => RZero
  | [MkPair _ r, ..hs] => RAdd r (Ring.RExpr.rights hs)

--| `p` to the power `k`, by repeated multiplication.
def Ring.powPoly (p: List Ring.Mono): (k: Nat) → List Ring.Mono
  | Zero => Ring.const (OfNat 1)
  | Succ k => Ring.mul p (Ring.powPoly p k)

--| The normal form of a side. Atom `i` is variable `2 * i + 1`, and a `Nat`
--| atom under `RNat` variable `2 * i`, as at `Int`.
def Ring.RExpr.poly: (expr: Ring.RExpr) → List Ring.Mono
  | RAtom i => Ring.single (Succ (Ring.twice i))
  | RNat e => Ring.NExpr.poly e
  | RZero => []
  | ROne => Ring.const (OfNat 1)
  | RAdd x y => Ring.add (Ring.RExpr.poly x) (Ring.RExpr.poly y)
  | RMul x y => Ring.mul (Ring.RExpr.poly x) (Ring.RExpr.poly y)
  | RNeg x => Ring.neg (Ring.RExpr.poly x)
  | RSub x y => Ring.add (Ring.RExpr.poly x) (Ring.neg (Ring.RExpr.poly y))
  | RPow x k => Ring.powPoly (Ring.RExpr.poly x) k

-- The meaning of a normal form

--| An integer as a number of the ring: `ofNat` of it, or the negative of
--| `ofNat` of its size.
def Ring.castInt [auto ring: CommutativeRing a]: (c: Int) → a
  | OfNat k => CommutativeRing.ofNat k
  | NegSucc k => -CommutativeRing.ofNat (Succ k)

--| The value of variable `v`: `Nat` atom `v / 2` (as a whole number of the
--| ring) for an even `v`, atom `v / 2` for an odd one.
@[tailrec]
def Ring.lookupIn [auto ring: CommutativeRing a]: (naturals: List Nat) → (atoms: List a) → (v: Nat) → a
  | ns, _, Zero => CommutativeRing.ofNat (Ring.natAt ns 0)
  | _, xs, Succ Zero => Ring.atIn xs 0
  | ns, xs, Succ (Succ v) => Ring.lookupIn (Ring.natTail ns) (Ring.tailIn xs) v

--| The value of variable `v` in `env`.
def Ring.varIn [auto ring: CommutativeRing a] (env: Ring.REnv a) (v: Nat): a :=
  Ring.lookupIn (Ring.REnv.nats env) (Ring.REnv.atoms env) v

--| The product of the variables' values.
@[allow "fold"] -- the ring proofs compute through its cons case, which `foldRight` doesn't reduce to
def Ring.prodIn [auto ring: CommutativeRing a] (env: Ring.REnv a): (vars: List Nat) → a
  | [] => Mul.one
  | [v, ..vs] => Ring.varIn env v * Ring.prodIn env vs

--| A monomial's value in `env`.
@[noReceiver]
def Ring.Mono.evalIn [auto ring: CommutativeRing a] (env: Ring.REnv a): (mono: Ring.Mono) → a
  | MkMono c vs => Ring.castInt c * Ring.prodIn env vs

--| A polynomial's value in `env`: the sum of its monomials'.
def Ring.Poly.evalIn [auto ring: CommutativeRing a] (env: Ring.REnv a): (poly: List Ring.Mono) → a
  | [] => Add.zero
  | [m, ..p] => Ring.Mono.evalIn env m + Ring.Poly.evalIn env p

-- Integers as numbers of the ring

--| `m - n` for naturals, as a number of the ring: `ofNat m - ofNat n`.
--| By induction on both: `m - 0` and `0 - (n + 1)` compute, and
--| subtracting `n + 1` from `m + 1` is subtracting `n` from `m`, where the
--| two `+ 1`s cancel in the ring.
theorem Ring.castSubNatNat ∀ [auto ring: CommutativeRing a] (m n: Nat):
    (Ring.castInt (Int.subNatNat m n): a) = (CommutativeRing.ofNat m: a) + -(CommutativeRing.ofNat n: a) :=
  match m, n with
    | m, Zero =>
      calc (Ring.castInt (Int.subNatNat m 0): a)
        _ = (CommutativeRing.ofNat m: a) := Eq.cong Ring.castInt (Int.subOfNats m 0).flipped
        _ = (CommutativeRing.ofNat m: a) + Add.zero := (CommutativeRing.addZero (CommutativeRing.ofNat m)).flipped
        _ = (CommutativeRing.ofNat m: a) + -(CommutativeRing.ofNat 0: a) :=
          Eq.cong
            (t => (CommutativeRing.ofNat m: a) + t)
            (Eq.trans CommutativeRing.negZero.flipped (Eq.cong (Neg.neg: a → a) CommutativeRing.ofNatZero.flipped))
    | Zero, Succ n =>
      calc (Ring.castInt (NegSucc n): a)
        _ = -(CommutativeRing.ofNat (Succ n): a) := byComputing
        _ = Add.zero + -(CommutativeRing.ofNat (Succ n): a) :=
          (Add.zeroAdd (-(CommutativeRing.ofNat (Succ n): a))).flipped
        _ = (CommutativeRing.ofNat 0: a) + -(CommutativeRing.ofNat (Succ n): a) :=
          Eq.cong (t => t + -(CommutativeRing.ofNat (Succ n): a)) CommutativeRing.ofNatZero.flipped
    | Succ m, Succ n =>
      calc (Ring.castInt (Int.subNatNat (Succ m) (Succ n)): a)
        _ = Ring.castInt (Int.subNatNat m n) := Eq.cong Ring.castInt (Int.subNatNatAddCancel m n 1)
        _ = (CommutativeRing.ofNat m: a) + -(CommutativeRing.ofNat n: a) := Ring.castSubNatNat m n
        _ = (CommutativeRing.ofNat m: a) + Mul.one + -(CommutativeRing.ofNat n + Mul.one) :=
          (calc (CommutativeRing.ofNat m: a) + Mul.one + -(CommutativeRing.ofNat n + Mul.one)
            _ = (CommutativeRing.ofNat m: a) + Mul.one + (-(CommutativeRing.ofNat n: a) + -Mul.one) :=
              Eq.cong
                (t => (CommutativeRing.ofNat m: a) + Mul.one + t)
                (CommutativeRing.negAdd (CommutativeRing.ofNat n) Mul.one)
            _ = (CommutativeRing.ofNat m: a) + (Mul.one + (-(CommutativeRing.ofNat n: a) + -Mul.one)) :=
              Add.assoc (CommutativeRing.ofNat m) Mul.one (-(CommutativeRing.ofNat n: a) + -Mul.one)
            _ = (CommutativeRing.ofNat m: a) + (-(CommutativeRing.ofNat n: a) + (Mul.one + -Mul.one)) :=
              Eq.cong
                (t => (CommutativeRing.ofNat m: a) + t)
                (CommutativeRing.addLeftComm Mul.one (-(CommutativeRing.ofNat n: a)) (-Mul.one))
            _ = (CommutativeRing.ofNat m: a) + (-(CommutativeRing.ofNat n: a) + Add.zero) :=
              Eq.cong (t => (CommutativeRing.ofNat m: a) + (-(CommutativeRing.ofNat n: a) + t)) (Neg.addNeg Mul.one)
            _ = (CommutativeRing.ofNat m: a) + -(CommutativeRing.ofNat n: a) :=
              Eq.cong
                (t => (CommutativeRing.ofNat m: a) + t)
                (CommutativeRing.addZero (-(CommutativeRing.ofNat n: a)))).flipped
        _ = (CommutativeRing.ofNat (Succ m): a) + -(CommutativeRing.ofNat (Succ n): a) :=
          Eq.cong2 (t u => (t: a) + -u) (CommutativeRing.ofNatSucc m).flipped (CommutativeRing.ofNatSucc n).flipped

--| Negating an integer negates it in the ring.
theorem Ring.castNeg ∀ [auto ring: CommutativeRing a] (c: Int): (Ring.castInt (Int.neg c): a) = -Ring.castInt c :=
  match c with
    | OfNat Zero =>
      calc (Ring.castInt (OfNat 0): a)
        _ = (CommutativeRing.ofNat 0: a) := byComputing
        _ = Add.zero := CommutativeRing.ofNatZero
        _ = -Add.zero := CommutativeRing.negZero.flipped
        _ = -(CommutativeRing.ofNat 0: a) := Eq.cong (Neg.neg: a → a) CommutativeRing.ofNatZero.flipped
    | OfNat (Succ n) => byComputing
    | NegSucc n => (CommutativeRing.negNeg (CommutativeRing.ofNat (Succ n))).flipped

--| Adding integers adds them in the ring. By the signs: two `OfNat`s are
--| `ofNatAdd`, mixed signs are `castSubNatNat`, and two negatives are the
--| negative of a sum of whole numbers.
theorem Ring.castAdd ∀ [auto ring: CommutativeRing a] (c d: Int):
    (Ring.castInt (Int.add c d): a) = Ring.castInt c + Ring.castInt d :=
  match c, d with
    | OfNat m, OfNat n => CommutativeRing.ofNatAdd m n
    | OfNat m, NegSucc n => Ring.castSubNatNat m (Succ n)
    | NegSucc m, OfNat n =>
      Eq.trans
        (Ring.castSubNatNat n (Succ m))
        (Add.comm (CommutativeRing.ofNat n) (-(CommutativeRing.ofNat (Succ m): a)))
    | NegSucc m, NegSucc n =>
      calc (Ring.castInt (NegSucc (Succ (m + n))): a)
        _ = -CommutativeRing.ofNat (Succ (Succ (m + n))) := byComputing
        _ = -(CommutativeRing.ofNat (Succ m + Succ n): a) :=
          Eq.cong
            (t => -(CommutativeRing.ofNat t: a))
            (Eq.trans (Nat.addSucc (Succ m) n) (Eq.cong Succ (Nat.succAdd m n))).flipped
        _ = -(CommutativeRing.ofNat (Succ m) + (CommutativeRing.ofNat (Succ n): a)) :=
          Eq.cong (Neg.neg: a → a) (CommutativeRing.ofNatAdd (Succ m) (Succ n))
        _ = -(CommutativeRing.ofNat (Succ m): a) + -(CommutativeRing.ofNat (Succ n): a) :=
          CommutativeRing.negAdd (CommutativeRing.ofNat (Succ m)) (CommutativeRing.ofNat (Succ n))

--| Multiplying integers multiplies them in the ring. By the signs, from
--| `ofNatMul`, with `mulNeg`, `negMul` and `negNeg` placing the negatives.
theorem Ring.castMul ∀ [auto ring: CommutativeRing a] (c d: Int):
    (Ring.castInt (Int.mul c d): a) = Ring.castInt c * Ring.castInt d :=
  match c, d with
    | OfNat m, OfNat n => CommutativeRing.ofNatMul m n
    | OfNat m, NegSucc n =>
      calc (Ring.castInt (Int.neg (OfNat (m * Succ n))): a)
        _ = -(CommutativeRing.ofNat (m * Succ n): a) := Ring.castNeg (OfNat (m * Succ n))
        _ = -(CommutativeRing.ofNat m * (CommutativeRing.ofNat (Succ n): a)) :=
          Eq.cong (Neg.neg: a → a) (CommutativeRing.ofNatMul m (Succ n))
        _ = (CommutativeRing.ofNat m: a) * -(CommutativeRing.ofNat (Succ n): a) :=
          (CommutativeRing.mulNeg (CommutativeRing.ofNat m) (CommutativeRing.ofNat (Succ n))).flipped
    | NegSucc m, OfNat n =>
      calc (Ring.castInt (Int.neg (OfNat (Succ m * n))): a)
        _ = -(CommutativeRing.ofNat (Succ m * n): a) := Ring.castNeg (OfNat (Succ m * n))
        _ = -(CommutativeRing.ofNat (Succ m) * (CommutativeRing.ofNat n: a)) :=
          Eq.cong (Neg.neg: a → a) (CommutativeRing.ofNatMul (Succ m) n)
        _ = -(CommutativeRing.ofNat (Succ m): a) * (CommutativeRing.ofNat n: a) :=
          (CommutativeRing.negMul (CommutativeRing.ofNat (Succ m)) (CommutativeRing.ofNat n)).flipped
    | NegSucc m, NegSucc n =>
      calc (Ring.castInt (OfNat (Succ m * Succ n)): a)
        _ = (CommutativeRing.ofNat (Succ m): a) * (CommutativeRing.ofNat (Succ n): a) :=
          CommutativeRing.ofNatMul (Succ m) (Succ n)
        _ = -(-(CommutativeRing.ofNat (Succ m): a) * (CommutativeRing.ofNat (Succ n): a)) :=
          (Eq.trans
            (Eq.cong
              (Neg.neg: a → a)
              (CommutativeRing.negMul (CommutativeRing.ofNat (Succ m)) (CommutativeRing.ofNat (Succ n))))
            (CommutativeRing.negNeg (CommutativeRing.ofNat (Succ m) * (CommutativeRing.ofNat (Succ n): a)))).flipped
        _ = -(CommutativeRing.ofNat (Succ m): a) * -(CommutativeRing.ofNat (Succ n): a) :=
          (CommutativeRing.mulNeg (-(CommutativeRing.ofNat (Succ m): a)) (CommutativeRing.ofNat (Succ n))).flipped

-- Variables

--| An even variable is a `Nat` atom, as a whole number of the ring.
theorem Ring.lookupNatIn ∀ [auto ring: CommutativeRing a] (i: Nat) (ns: List Nat) (xs: List a):
    Ring.lookupIn ns xs (Ring.twice i) = CommutativeRing.ofNat (Ring.natAt ns i) :=
  match i, ns with
    | Zero, ns => byComputing
    | Succ i, [] => Ring.lookupNatIn i [] (Ring.tailIn xs)
    | Succ i, [n, ..ns] => Ring.lookupNatIn i ns (Ring.tailIn xs)

--| An odd variable is an atom of the ring.
theorem Ring.lookupAtomIn ∀ [auto ring: CommutativeRing a] (j: Nat) (ns: List Nat) (xs: List a):
    Ring.lookupIn ns xs (Succ (Ring.twice j)) = Ring.atIn xs j :=
  match j, xs with
    | Zero, xs => byComputing
    | Succ j, [] => Ring.lookupAtomIn j (Ring.natTail ns) []
    | Succ j, [x, ..xs] => Ring.lookupAtomIn j (Ring.natTail ns) xs

--| Inserting a variable into a sorted product multiplies by it.
theorem Ring.prodInsertVarIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (v: Nat) (ws: List Nat):
    Ring.prodIn env (Ring.insertVar v ws) = Ring.varIn env v * Ring.prodIn env ws :=
  match ws with
    | [] => byComputing
    | [w, ..ws] =>
      match h: Nat.leq v w with
        | True => byComputing
        | False =>
          Eq.trans
            (Eq.cong (t => Ring.varIn env w * t) (Ring.prodInsertVarIn env v ws))
            (CommutativeRing.mulLeftComm (Ring.varIn env w) (Ring.varIn env v) (Ring.prodIn env ws))

--| The variables of a product of monomials multiply.
theorem Ring.prodMulVarsIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (vs ws: List Nat):
    Ring.prodIn env (Ring.mulVars vs ws) = Ring.prodIn env vs * Ring.prodIn env ws :=
  match vs with
    | [] => (Mul.oneMul (Ring.prodIn env ws)).flipped
    | [v, ..vs] =>
      calc Ring.prodIn env (Ring.insertVar v (Ring.mulVars vs ws))
        _ = Ring.varIn env v * Ring.prodIn env (Ring.mulVars vs ws) := Ring.prodInsertVarIn env v (Ring.mulVars vs ws)
        _ = Ring.varIn env v * (Ring.prodIn env vs * Ring.prodIn env ws) :=
          Eq.cong (t => Ring.varIn env v * t) (Ring.prodMulVarsIn env vs ws)
        _ = Ring.varIn env v * Ring.prodIn env vs * Ring.prodIn env ws :=
          (Mul.assoc (Ring.varIn env v) (Ring.prodIn env vs) (Ring.prodIn env ws)).flipped

-- Polynomials

--| A monomial in front of a polynomial adds its value (and a zero
--| coefficient, which `Ring.cons` drops, adds zero).
theorem Ring.evalConsIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (c: Int) (vs: List Nat) (p: List Ring.Mono):
    Ring.Poly.evalIn env (Ring.cons c vs p) = Ring.castInt c * Ring.prodIn env vs + Ring.Poly.evalIn env p :=
  match c with
    | OfNat Zero =>
      calc Ring.Poly.evalIn env p
        _ = Add.zero + Ring.Poly.evalIn env p := (Add.zeroAdd (Ring.Poly.evalIn env p)).flipped
        _ = Ring.castInt (OfNat 0) * Ring.prodIn env vs + Ring.Poly.evalIn env p :=
          Eq.cong
            (t => t + Ring.Poly.evalIn env p)
            (Eq.trans
              (CommutativeRing.zeroMul (Ring.prodIn env vs)).flipped
              (Eq.cong (t => t * Ring.prodIn env vs) CommutativeRing.ofNatZero.flipped))
    | OfNat (Succ _) | NegSucc _ => byComputing

--| Inserting a monomial into a polynomial adds its value. By induction
--| on the polynomial: in front of a greater monomial or at the end it is
--| `evalConsIn`; beside one alike, the coefficients add (`castAdd`, then
--| `addMul`); past a smaller one, the sums reorder (`addLeftComm`).
theorem Ring.evalInsertIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (c: Int)
    (vs: List Nat) (p: List Ring.Mono):
    Ring.Poly.evalIn env (Ring.insert c vs p) = Ring.castInt c * Ring.prodIn env vs + Ring.Poly.evalIn env p :=
  match p with
    | [] => Ring.evalConsIn env c vs []
    | [MkMono d ws, ..p] =>
      match h: Ring.cmp vs ws with
        | Less => Ring.evalConsIn env c vs [MkMono d ws, ..p]
        | Equal =>
          calc Ring.Poly.evalIn env (Ring.cons (Int.add c d) ws p)
            _ = Ring.castInt (Int.add c d) * Ring.prodIn env ws + Ring.Poly.evalIn env p :=
              Ring.evalConsIn env (Int.add c d) ws p
            _ = Ring.castInt c * Ring.prodIn env ws + Ring.castInt d * Ring.prodIn env ws + Ring.Poly.evalIn env p :=
              Eq.cong
                (t => t + Ring.Poly.evalIn env p)
                (Eq.trans
                  (Eq.cong (t => t * Ring.prodIn env ws) (Ring.castAdd c d))
                  (CommutativeRing.addMul (Ring.castInt c) (Ring.castInt d) (Ring.prodIn env ws)))
            _ = Ring.castInt c * Ring.prodIn env ws + (Ring.castInt d * Ring.prodIn env ws + Ring.Poly.evalIn env p) :=
              Add.assoc
                (Ring.castInt c * Ring.prodIn env ws)
                (Ring.castInt d * Ring.prodIn env ws)
                (Ring.Poly.evalIn env p)
            _ = Ring.castInt c * Ring.prodIn env vs + (Ring.castInt d * Ring.prodIn env ws + Ring.Poly.evalIn env p) :=
              Eq.cong
                (t =>
                  Ring.castInt c * Ring.prodIn env t + (Ring.castInt d * Ring.prodIn env ws + Ring.Poly.evalIn env p))
                (Ring.cmpEq vs ws h).flipped
        | Greater =>
          Eq.trans
            (Eq.cong (t => Ring.castInt d * Ring.prodIn env ws + t) (Ring.evalInsertIn env c vs p))
            (CommutativeRing.addLeftComm
              (Ring.castInt d * Ring.prodIn env ws)
              (Ring.castInt c * Ring.prodIn env vs)
              (Ring.Poly.evalIn env p))

--| The sum of two normal forms means the sum of their values.
theorem Ring.evalAddIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (p q: List Ring.Mono):
    Ring.Poly.evalIn env (Ring.add p q) = Ring.Poly.evalIn env p + Ring.Poly.evalIn env q :=
  match p with
    | [] => (Add.zeroAdd (Ring.Poly.evalIn env q)).flipped
    | [MkMono c vs, ..p] =>
      calc Ring.Poly.evalIn env (Ring.insert c vs (Ring.add p q))
        _ = Ring.castInt c * Ring.prodIn env vs + Ring.Poly.evalIn env (Ring.add p q) :=
          Ring.evalInsertIn env c vs (Ring.add p q)
        _ = Ring.castInt c * Ring.prodIn env vs + (Ring.Poly.evalIn env p + Ring.Poly.evalIn env q) :=
          Eq.cong (t => Ring.castInt c * Ring.prodIn env vs + t) (Ring.evalAddIn env p q)
        _ = Ring.castInt c * Ring.prodIn env vs + Ring.Poly.evalIn env p + Ring.Poly.evalIn env q :=
          (Add.assoc (Ring.castInt c * Ring.prodIn env vs) (Ring.Poly.evalIn env p) (Ring.Poly.evalIn env q)).flipped

--| A normal form times one monomial means the product of their values.
--| By induction on the polynomial: each product's coefficient is
--| `castMul` and its variables `prodMulVarsIn`, regrouped by `mulMulSwap`,
--| and the products add up by `mulAdd`.
theorem Ring.evalScaleIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (c: Int)
    (vs: List Nat) (q: List Ring.Mono):
    Ring.Poly.evalIn env (Ring.scale c vs q) = Ring.castInt c * Ring.prodIn env vs * Ring.Poly.evalIn env q :=
  match q with
    | [] => (CommutativeRing.mulZero (Ring.castInt c * Ring.prodIn env vs)).flipped
    | [MkMono d ws, ..q] =>
      calc Ring.Poly.evalIn env (Ring.insert (Int.mul c d) (Ring.mulVars vs ws) (Ring.scale c vs q))
        _ = Ring.castInt (Int.mul c d) * Ring.prodIn env (Ring.mulVars vs ws)
            + Ring.Poly.evalIn env (Ring.scale c vs q) :=
          Ring.evalInsertIn env (Int.mul c d) (Ring.mulVars vs ws) (Ring.scale c vs q)
        _ = Ring.castInt c * Ring.prodIn env vs * (Ring.castInt d * Ring.prodIn env ws)
            + Ring.Poly.evalIn env (Ring.scale c vs q) :=
          Eq.cong
            (t => t + Ring.Poly.evalIn env (Ring.scale c vs q))
            (Eq.trans
              (Eq.cong2 (t u => t * u) (Ring.castMul c d) (Ring.prodMulVarsIn env vs ws))
              (CommutativeRing.mulMulSwap (Ring.castInt c) (Ring.castInt d) (Ring.prodIn env vs) (Ring.prodIn env ws)))
        _ = Ring.castInt c * Ring.prodIn env vs * (Ring.castInt d * Ring.prodIn env ws)
            + Ring.castInt c * Ring.prodIn env vs * Ring.Poly.evalIn env q :=
          Eq.cong
            (t => Ring.castInt c * Ring.prodIn env vs * (Ring.castInt d * Ring.prodIn env ws) + t)
            (Ring.evalScaleIn env c vs q)
        _ = Ring.castInt c * Ring.prodIn env vs * (Ring.castInt d * Ring.prodIn env ws + Ring.Poly.evalIn env q) :=
          (CommutativeRing.mulAdd
            (Ring.castInt c * Ring.prodIn env vs)
            (Ring.castInt d * Ring.prodIn env ws)
            (Ring.Poly.evalIn env q)).flipped

--| The product of two normal forms means the product of their values.
theorem Ring.evalMulIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (p q: List Ring.Mono):
    Ring.Poly.evalIn env (Ring.mul p q) = Ring.Poly.evalIn env p * Ring.Poly.evalIn env q :=
  match p with
    | [] => (CommutativeRing.zeroMul (Ring.Poly.evalIn env q)).flipped
    | [MkMono c vs, ..p] =>
      calc Ring.Poly.evalIn env (Ring.add (Ring.scale c vs q) (Ring.mul p q))
        _ = Ring.Poly.evalIn env (Ring.scale c vs q) + Ring.Poly.evalIn env (Ring.mul p q) :=
          Ring.evalAddIn env (Ring.scale c vs q) (Ring.mul p q)
        _ = Ring.castInt c * Ring.prodIn env vs * Ring.Poly.evalIn env q
            + Ring.Poly.evalIn env p * Ring.Poly.evalIn env q :=
          Eq.cong2 (t u => t + u) (Ring.evalScaleIn env c vs q) (Ring.evalMulIn env p q)
        _ = (Ring.castInt c * Ring.prodIn env vs + Ring.Poly.evalIn env p) * Ring.Poly.evalIn env q :=
          (CommutativeRing.addMul
            (Ring.castInt c * Ring.prodIn env vs)
            (Ring.Poly.evalIn env p)
            (Ring.Poly.evalIn env q)).flipped

--| A normal form negated means its value negated.
theorem Ring.evalNegIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (p: List Ring.Mono):
    Ring.Poly.evalIn env (Ring.neg p) = -Ring.Poly.evalIn env p :=
  calc Ring.Poly.evalIn env (Ring.scale (NegSucc 0) [] p)
    _ = -(CommutativeRing.ofNat 1: a) * Mul.one * Ring.Poly.evalIn env p := Ring.evalScaleIn env (NegSucc 0) [] p
    _ = -Mul.one * Ring.Poly.evalIn env p :=
      Eq.cong
        (t => t * Ring.Poly.evalIn env p)
        (Eq.trans (Mul.mulOne (-(CommutativeRing.ofNat 1: a))) (Eq.cong (Neg.neg: a → a) CommutativeRing.ofNatOne))
    _ = -(Mul.one * Ring.Poly.evalIn env p) := CommutativeRing.negMul Mul.one (Ring.Poly.evalIn env p)
    _ = -Ring.Poly.evalIn env p := Eq.cong (Neg.neg: a → a) (Mul.oneMul (Ring.Poly.evalIn env p))

--| A constant polynomial means its integer, in the ring.
theorem Ring.evalConstIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (c: Int):
    Ring.Poly.evalIn env (Ring.const c) = Ring.castInt c :=
  calc Ring.Poly.evalIn env (Ring.const c)
    _ = Ring.castInt c * Mul.one + Add.zero := Ring.evalConsIn env c [] []
    _ = Ring.castInt c * Mul.one := CommutativeRing.addZero (Ring.castInt c * Mul.one)
    _ = Ring.castInt c := Mul.mulOne (Ring.castInt c)

--| The polynomial of one variable means that variable's value.
theorem Ring.evalSingleIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (v: Nat):
    Ring.Poly.evalIn env (Ring.single v) = Ring.varIn env v :=
  calc Ring.Poly.evalIn env (Ring.single v)
    _ = CommutativeRing.ofNat 1 * (Ring.varIn env v * Mul.one) + Add.zero := byComputing
    _ = CommutativeRing.ofNat 1 * (Ring.varIn env v * Mul.one) :=
      CommutativeRing.addZero (CommutativeRing.ofNat 1 * (Ring.varIn env v * Mul.one))
    _ = Mul.one * Ring.varIn env v := Eq.cong2 (t u => t * u) CommutativeRing.ofNatOne (Mul.mulOne (Ring.varIn env v))
    _ = Ring.varIn env v := Mul.oneMul (Ring.varIn env v)

--| A normal form to the power `k` means its value to the power `k`, by the
--| ring's `pow` laws.
theorem Ring.evalPowIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (p: List Ring.Mono) (k: Nat):
    Ring.Poly.evalIn env (Ring.powPoly p k) = CommutativeRing.pow (Ring.Poly.evalIn env p) k :=
  match k with
    | Zero =>
      calc Ring.Poly.evalIn env (Ring.const (OfNat 1))
        _ = CommutativeRing.ofNat 1 := Ring.evalConstIn env (OfNat 1)
        _ = Mul.one := CommutativeRing.ofNatOne
        _ = CommutativeRing.pow (Ring.Poly.evalIn env p) 0 := (CommutativeRing.powZero (Ring.Poly.evalIn env p)).flipped
    | Succ k =>
      calc Ring.Poly.evalIn env (Ring.mul p (Ring.powPoly p k))
        _ = Ring.Poly.evalIn env p * Ring.Poly.evalIn env (Ring.powPoly p k) := Ring.evalMulIn env p (Ring.powPoly p k)
        _ = Ring.Poly.evalIn env p * CommutativeRing.pow (Ring.Poly.evalIn env p) k :=
          Eq.cong (t => Ring.Poly.evalIn env p * t) (Ring.evalPowIn env p k)
        _ = CommutativeRing.pow (Ring.Poly.evalIn env p) (Succ k) :=
          (CommutativeRing.powSucc (Ring.Poly.evalIn env p) k).flipped

-- The normal form of a side means the side.

--| A `Nat` side's normal form means the whole number it stands for. By
--| induction on the side, each node by the matching `eval…In` lemma and
--| `ofNat`'s laws.
theorem Ring.NExpr.soundIn ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (e: Ring.NExpr):
    Ring.Poly.evalIn env (Ring.NExpr.poly e) = CommutativeRing.ofNat (Ring.REnv.natEval env e) :=
  match e with
    | NAtom i =>
      Eq.trans (Ring.evalSingleIn env (Ring.twice i)) (Ring.lookupNatIn i (Ring.REnv.nats env) (Ring.REnv.atoms env))
    | NNum n => Ring.evalConstIn env (OfNat n)
    | NAdd x y =>
      calc Ring.Poly.evalIn env (Ring.add (Ring.NExpr.poly x) (Ring.NExpr.poly y))
        _ = Ring.Poly.evalIn env (Ring.NExpr.poly x) + Ring.Poly.evalIn env (Ring.NExpr.poly y) :=
          Ring.evalAddIn env (Ring.NExpr.poly x) (Ring.NExpr.poly y)
        _ = CommutativeRing.ofNat (Ring.REnv.natEval env x) + CommutativeRing.ofNat (Ring.REnv.natEval env y) :=
          Eq.cong2 (t u => t + u) (Ring.NExpr.soundIn env x) (Ring.NExpr.soundIn env y)
        _ = CommutativeRing.ofNat (Ring.REnv.natEval env x + Ring.REnv.natEval env y) :=
          (CommutativeRing.ofNatAdd (Ring.REnv.natEval env x) (Ring.REnv.natEval env y)).flipped
    | NMul x y =>
      calc Ring.Poly.evalIn env (Ring.mul (Ring.NExpr.poly x) (Ring.NExpr.poly y))
        _ = Ring.Poly.evalIn env (Ring.NExpr.poly x) * Ring.Poly.evalIn env (Ring.NExpr.poly y) :=
          Ring.evalMulIn env (Ring.NExpr.poly x) (Ring.NExpr.poly y)
        _ = CommutativeRing.ofNat (Ring.REnv.natEval env x) * CommutativeRing.ofNat (Ring.REnv.natEval env y) :=
          Eq.cong2 (t u => t * u) (Ring.NExpr.soundIn env x) (Ring.NExpr.soundIn env y)
        _ = CommutativeRing.ofNat (Ring.REnv.natEval env x * Ring.REnv.natEval env y) :=
          (CommutativeRing.ofNatMul (Ring.REnv.natEval env x) (Ring.REnv.natEval env y)).flipped
    | NSucc x =>
      calc Ring.Poly.evalIn env (Ring.add (Ring.NExpr.poly x) (Ring.const (OfNat 1)))
        _ = Ring.Poly.evalIn env (Ring.NExpr.poly x) + Ring.Poly.evalIn env (Ring.const (OfNat 1)) :=
          Ring.evalAddIn env (Ring.NExpr.poly x) (Ring.const (OfNat 1))
        _ = CommutativeRing.ofNat (Ring.REnv.natEval env x) + CommutativeRing.ofNat 1 :=
          Eq.cong2 (t u => t + u) (Ring.NExpr.soundIn env x) (Ring.evalConstIn env (OfNat 1))
        _ = CommutativeRing.ofNat (Ring.REnv.natEval env x + 1) :=
          (CommutativeRing.ofNatAdd (Ring.REnv.natEval env x) 1).flipped
        _ = CommutativeRing.ofNat (Succ (Ring.REnv.natEval env x)) :=
          Eq.cong CommutativeRing.ofNat (Ring.natAddOne (Ring.REnv.natEval env x))

--| A side's normal form means the side, in every commutative ring. By
--| induction on the side, each node by the matching `eval…In` lemma; a
--| subtraction is adding the negative (`subEq`).
theorem Ring.RExpr.sound ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (e: Ring.RExpr):
    Ring.Poly.evalIn env (Ring.RExpr.poly e) = Ring.RExpr.eval env e :=
  match e with
    | RAtom i =>
      Eq.trans
        (Ring.evalSingleIn env (Succ (Ring.twice i)))
        (Ring.lookupAtomIn i (Ring.REnv.nats env) (Ring.REnv.atoms env))
    | RNat e => Ring.NExpr.soundIn env e
    | RZero => byComputing
    | ROne => Eq.trans (Ring.evalConstIn env (OfNat 1)) CommutativeRing.ofNatOne
    | RAdd x y =>
      Eq.trans
        (Ring.evalAddIn env (Ring.RExpr.poly x) (Ring.RExpr.poly y))
        (Eq.cong2 (t u => t + u) (Ring.RExpr.sound env x) (Ring.RExpr.sound env y))
    | RMul x y =>
      Eq.trans
        (Ring.evalMulIn env (Ring.RExpr.poly x) (Ring.RExpr.poly y))
        (Eq.cong2 (t u => t * u) (Ring.RExpr.sound env x) (Ring.RExpr.sound env y))
    | RNeg x => Eq.trans (Ring.evalNegIn env (Ring.RExpr.poly x)) (Eq.cong (Neg.neg: a → a) (Ring.RExpr.sound env x))
    | RSub x y =>
      calc Ring.Poly.evalIn env (Ring.add (Ring.RExpr.poly x) (Ring.neg (Ring.RExpr.poly y)))
        _ = Ring.Poly.evalIn env (Ring.RExpr.poly x) + Ring.Poly.evalIn env (Ring.neg (Ring.RExpr.poly y)) :=
          Ring.evalAddIn env (Ring.RExpr.poly x) (Ring.neg (Ring.RExpr.poly y))
        _ = Ring.RExpr.eval env x + -Ring.RExpr.eval env y :=
          Eq.cong2
            (t u => t + u)
            (Ring.RExpr.sound env x)
            (Eq.trans (Ring.evalNegIn env (Ring.RExpr.poly y)) (Eq.cong (Neg.neg: a → a) (Ring.RExpr.sound env y)))
        _ = Ring.RExpr.eval env x - Ring.RExpr.eval env y :=
          (CommutativeRing.subEq (Ring.RExpr.eval env x) (Ring.RExpr.eval env y)).flipped
    | RPow x k =>
      Eq.trans
        (Ring.evalPowIn env (Ring.RExpr.poly x) k)
        (Eq.cong (t => CommutativeRing.pow t k) (Ring.RExpr.sound env x))

-- Equal normal forms, equal sides: what `algebra` applies, with `byComputing` for `ok`.

--| Two sides with the same normal form are equal, in every commutative ring
--| and for every value of the atoms.
theorem Ring.prove ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a) (x y: Ring.RExpr)
    (ok: Ring.RExpr.poly x = Ring.RExpr.poly y):
    Ring.RExpr.eval env x = Ring.RExpr.eval env y :=
  calc Ring.RExpr.eval env x
    _ = Ring.Poly.evalIn env (Ring.RExpr.poly x) := (Ring.RExpr.sound env x).flipped
    _ = Ring.Poly.evalIn env (Ring.RExpr.poly y) := Eq.cong (Ring.Poly.evalIn env) ok
    _ = Ring.RExpr.eval env y := Ring.RExpr.sound env y

--| A hypothesis turned round, `algebra [h]` using `h: l = r` as `r = l`.
theorem Ring.flipIn ∀ [a: Type] (l r: a) (h: l = r): r = l := h.flipped

--| A hypothesis with a coefficient, `algebra [c * h]`: `c * l = c * r`.
theorem Ring.scaleIn ∀ [auto ring: CommutativeRing a] (c l r: a) (h: l = r): c * l = c * r := Eq.cong (t => c * t) h

--| When the hypotheses hold, their left sides add up to their right sides'.
theorem Ring.RExpr.sidesAgree ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a)
    (hs: List (Pair Ring.RExpr Ring.RExpr)) (h: Ring.RExpr.allHold env hs):
    Ring.RExpr.eval env (Ring.RExpr.lefts hs) = Ring.RExpr.eval env (Ring.RExpr.rights hs) :=
  match hs with
    | [] => byComputing
    | [MkPair l r, ..hs] => Eq.cong2 (t u => t + u) h.left (Ring.RExpr.sidesAgree env hs h.right)

--| With hypotheses `l1 = r1`, …: if `x + (r1 + …)` and `y + (l1 + …)` have
--| the same normal form, then `x = y`, since the two sums are equal and
--| cancel.
theorem Ring.proveWith ∀ [auto ring: CommutativeRing a] (env: Ring.REnv a)
    (x y: Ring.RExpr) (hs: List (Pair Ring.RExpr Ring.RExpr))
    (ok: Ring.RExpr.poly (RAdd x (Ring.RExpr.rights hs)) = Ring.RExpr.poly (RAdd y (Ring.RExpr.lefts hs)))
    (h: Ring.RExpr.allHold env hs):
    Ring.RExpr.eval env x = Ring.RExpr.eval env y :=
  CommutativeRing.addRightCancel
    (Ring.RExpr.eval env x)
    (Ring.RExpr.eval env y)
    (Ring.RExpr.eval env (Ring.RExpr.rights hs))
    (Eq.trans
      (Ring.prove env (RAdd x (Ring.RExpr.rights hs)) (RAdd y (Ring.RExpr.lefts hs)) ok)
      (Eq.cong (t => Ring.RExpr.eval env y + t) (Ring.RExpr.sidesAgree env hs h)))

--| Hand-written uses, as `algebra` writes them: `(a + b) * (a - b) = a * a - b * b`
--| in every commutative ring, and `a = 2 * b` times 2 at `Int`'s instance.
theorem Ring.proveExample ∀ [auto ring: CommutativeRing c] (a b: c): (a + b) * (a - b) = a * a - b * b :=
  Ring.prove
    (MkREnv [] [a, b])
    (RMul (RAdd (RAtom 0) (RAtom 1)) (RSub (RAtom 0) (RAtom 1)))
    (RSub (RMul (RAtom 0) (RAtom 0)) (RMul (RAtom 1) (RAtom 1)))
    byComputing

theorem Ring.proveWithExample ∀ (a b: Int) (h: a = 2 * b): 2 * a = 4 * b :=
  Ring.proveWith
    (MkREnv [] [a, b])
    (RMul (RNat (NNum 2)) (RAtom 0))
    (RMul (RNat (NNum 4)) (RAtom 1))
    [MkPair (RMul (RNat (NNum 2)) (RAtom 0)) (RMul (RNat (NNum 2)) (RMul (RNat (NNum 2)) (RAtom 1)))]
    byComputing
    (Both (Ring.scaleIn 2 a (2 * b) h) Trivial)

test "powPoly multiplies out" :=
  Ring.Poly.evalIn (MkREnv [] [(3: Int)]) (Ring.RExpr.poly (RPow (RAdd (RAtom 0) ROne) 3)) == 64
