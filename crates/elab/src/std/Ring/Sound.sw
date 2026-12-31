--| The soundness of `Std.Ring` (std/Ring/Ring.sw): a polynomial's normal form
--| means the same as the polynomial, in every environment ([`Ring.NExpr.sound`],
--| [`Ring.ZExpr.sound`]), so two sides with the same normal form are equal
--| ([`Ring.proveNat`], [`Ring.proveInt`]), and with hypotheses added to the other
--| side, equal once they are cancelled ([`Ring.proveNatWith`],
--| [`Ring.proveIntWith`]).
-- (docs/proposals/proof-automation.md §6.2)
-- It uses `Int`'s ring laws and nothing about lists from the library:
-- soundness doesn't need the normal form to be sorted, only that monomials
-- `Ring.cmp` calls alike are.

import Ring.Env (MkEnv)
import Ring.NExpr (NAtom, NNum, NAdd, NMul, NSucc)
import Ring.ZExpr (ZAtom, ZNum, ZAdd, ZMul, ZNeg, ZSub, ZOfNat, ZNegSucc)
import Ring.Mono (MkMono)

-- Rearranging sums and products

theorem Ring.addLeftComm ∀ (a b c: Int): Int.add a (Int.add b c) = Int.add b (Int.add a c) :=
  calc Int.add a (Int.add b c)
    _ = Int.add (Int.add a b) c := (Int.addAssoc a b c).flipped
    _ = Int.add (Int.add b a) c := Eq.cong (t => Int.add t c) (Int.addComm a b)
    _ = Int.add b (Int.add a c) := Int.addAssoc b a c

theorem Ring.mulLeftComm ∀ (a b c: Int): Int.mul a (Int.mul b c) = Int.mul b (Int.mul a c) :=
  calc Int.mul a (Int.mul b c)
    _ = Int.mul (Int.mul a b) c := (Int.mulAssoc a b c).flipped
    _ = Int.mul (Int.mul b a) c := Eq.cong (t => Int.mul t c) (Int.mulComm a b)
    _ = Int.mul b (Int.mul a c) := Int.mulAssoc b a c

theorem Ring.mulMulSwap ∀ (a b c d: Int): Int.mul (Int.mul a b) (Int.mul c d) = Int.mul (Int.mul a c) (Int.mul b d) :=
  calc a * b * (c * d)
    _ = a * (b * (c * d)) := Int.mulAssoc a b (Int.mul c d)
    _ = a * (c * (b * d)) := Eq.cong (Int.mul a) (Ring.mulLeftComm b c d)
    _ = a * c * (b * d) := Eq.flipped (Int.mulAssoc a c (Int.mul b d))

theorem Ring.addNegCancel ∀ (a c: Int): Int.add (Int.add a c) (Int.neg c) = a := calc Int.add (Int.add a c) (Int.neg c)
  _ = Int.add a (Int.add c (Int.neg c)) := Int.addAssoc a c (Int.neg c)
  _ = Int.add a (OfNat 0) := Eq.cong (Int.add a) (Int.addNeg c)
  _ = a := Int.addZero a

theorem Ring.addRightCancel ∀ (a b c: Int) (h: Int.add a c = Int.add b c): a = b := calc a
  _ = Int.add (Int.add a c) (Int.neg c) := (Ring.addNegCancel a c).flipped
  _ = Int.add (Int.add b c) (Int.neg c) := Eq.cong (t => Int.add t (Int.neg c)) h
  _ = b := Ring.addNegCancel b c

theorem Ring.natAddRightCancel ∀ (a b c: Nat) (h: a + c = b + c): a = b :=
  Int.ofNatInjective a b (Ring.addRightCancel (OfNat a) (OfNat b) (OfNat c) (Eq.cong OfNat h))

theorem Ring.natAddOne ∀ (n: Nat): n + 1 = Succ n := Eq.trans (Nat.addSucc n 0) (Eq.cong Succ (Nat.addZero n))

-- Variables

theorem Ring.lookupNat ∀ (i: Nat) (ns: List Nat) (is: List Int):
    Ring.lookup ns is (Ring.twice i) = OfNat (Ring.natAt ns i) :=
  match i, ns with
    | Zero, ns => byComputing
    | Succ i, [] => Ring.lookupNat i [] (Ring.intTail is)
    | Succ i, [n, ..ns] => Ring.lookupNat i ns (Ring.intTail is)

theorem Ring.lookupInt ∀ (j: Nat) (ns: List Nat) (is: List Int):
    Ring.lookup ns is (Succ (Ring.twice j)) = Ring.intAt is j :=
  match j, is with
    | Zero, is => byComputing
    | Succ j, [] => Ring.lookupInt j (Ring.natTail ns) []
    | Succ j, [x, ..xs] => Ring.lookupInt j (Ring.natTail ns) xs

theorem Ring.prodInsertVar ∀ (env: Ring.Env) (v: Nat) (ws: List Nat):
    Ring.prod env (Ring.insertVar v ws) = Int.mul (Ring.var env v) (Ring.prod env ws) :=
  match ws with
    | [] => byComputing
    | [w, ..ws] =>
      match h: Nat.leq v w with
        | True => byComputing
        | False =>
          Eq.trans
            (Eq.cong (Int.mul (Ring.var env w)) (Ring.prodInsertVar env v ws))
            (Ring.mulLeftComm (Ring.var env w) (Ring.var env v) (Ring.prod env ws))

theorem Ring.prodMulVars ∀ (env: Ring.Env) (vs ws: List Nat):
    Ring.prod env (Ring.mulVars vs ws) = Int.mul (Ring.prod env vs) (Ring.prod env ws) :=
  match vs with
    | [] => Eq.flipped (Int.oneMul (Ring.prod env ws))
    | [v, ..vs] =>
      calc Ring.prod env (Ring.insertVar v (Ring.mulVars vs ws))
        _ = Ring.var env v * Ring.prod env (Ring.mulVars vs ws) := Ring.prodInsertVar env v (Ring.mulVars vs ws)
        _ = Ring.var env v * (Ring.prod env vs * Ring.prod env ws) :=
          Eq.cong (Int.mul (Ring.var env v)) (Ring.prodMulVars env vs ws)
        _ = Ring.var env v * Ring.prod env vs * Ring.prod env ws :=
          Eq.flipped (Int.mulAssoc (Ring.var env v) (Ring.prod env vs) (Ring.prod env ws))

-- Monomials `Ring.cmp` calls alike have the same variables.

--| Whether an ordering is `Equal`.
def Ring.isEqual: (ordering: Ordering) → Bool
  | Less => False
  | Equal => True
  | Greater => False

theorem Ring.lessNotEqual ∀ (h: Less = Equal): Void := Bool.falseNotTrue (Eq.cong Ring.isEqual h)

theorem Ring.greaterNotEqual ∀ (h: Greater = Equal): Void := Bool.falseNotTrue (Eq.cong Ring.isEqual h)

theorem Ring.cmpEq ∀ (vs ws: List Nat) (h: Ring.cmp vs ws = Equal): vs = ws := match vs, ws with
  | [], [] => byComputing
  | [v, ..vs], [w, ..ws] =>
    match e: Nat.equal v w with
      | True => Eq.trans (Eq.cong (t => [t, ..vs]) e.read) (Eq.cong (Cons w) (Ring.cmpEq vs ws h))
      | False =>
        match f: Nat.leq v w with
          | False => (Ring.greaterNotEqual h).impossible

-- Polynomials

theorem Ring.evalCons ∀ (env: Ring.Env) (c: Int) (vs: List Nat) (p: List Ring.Mono):
    Ring.Poly.eval env (Ring.cons c vs p) = Int.add (Int.mul c (Ring.prod env vs)) (Ring.Poly.eval env p) :=
  match c with
    | OfNat Zero =>
      Eq.flipped
        (Eq.trans
          (Eq.cong (t => Int.add t (Ring.Poly.eval env p)) (Int.zeroMul (Ring.prod env vs)))
          (Int.zeroAdd (Ring.Poly.eval env p)))
    | OfNat (Succ _) | NegSucc _ => byComputing

theorem Ring.evalInsert ∀ (env: Ring.Env) (c: Int) (vs: List Nat) (p: List Ring.Mono):
    Ring.Poly.eval env (Ring.insert c vs p) = Int.add (Int.mul c (Ring.prod env vs)) (Ring.Poly.eval env p) :=
  match p with
    | [] => Ring.evalCons env c vs []
    | [MkMono d ws, ..p] =>
      match h: Ring.cmp vs ws with
        | Less => Ring.evalCons env c vs [MkMono d ws, ..p]
        | Equal =>
          calc Ring.Poly.eval env (Ring.cons (c + d) ws p)
            _ = (c + d) * Ring.prod env ws + Ring.Poly.eval env p := Ring.evalCons env (Int.add c d) ws p
            _ = c * Ring.prod env ws + (d * Ring.prod env ws) + Ring.Poly.eval env p :=
              Eq.cong (t => Int.add t (Ring.Poly.eval env p)) (Int.mulDistribRight c d (Ring.prod env ws))
            _ = c * Ring.prod env ws + (d * Ring.prod env ws + Ring.Poly.eval env p) :=
              Int.addAssoc (Int.mul c (Ring.prod env ws)) (Int.mul d (Ring.prod env ws)) (Ring.Poly.eval env p)
            _ = c * Ring.prod env vs + (d * Ring.prod env ws + Ring.Poly.eval env p) :=
              Eq.cong
                (t =>
                  Int.add (Int.mul c (Ring.prod env t)) (Int.add (Int.mul d (Ring.prod env ws)) (Ring.Poly.eval env p)))
                (Ring.cmpEq vs ws h).flipped
        | Greater =>
          Eq.trans
            (Eq.cong (Int.add (Int.mul d (Ring.prod env ws))) (Ring.evalInsert env c vs p))
            (Ring.addLeftComm (Int.mul d (Ring.prod env ws)) (Int.mul c (Ring.prod env vs)) (Ring.Poly.eval env p))

theorem Ring.evalAdd ∀ (env: Ring.Env) (p q: List Ring.Mono):
    Ring.Poly.eval env (Ring.add p q) = Int.add (Ring.Poly.eval env p) (Ring.Poly.eval env q) :=
  match p with
    | [] => Eq.flipped (Int.zeroAdd (Ring.Poly.eval env q))
    | [MkMono c vs, ..p] =>
      calc Ring.Poly.eval env (Ring.insert c vs (Ring.add p q))
        _ = c * Ring.prod env vs + Ring.Poly.eval env (Ring.add p q) := Ring.evalInsert env c vs (Ring.add p q)
        _ = c * Ring.prod env vs + (Ring.Poly.eval env p + Ring.Poly.eval env q) :=
          Eq.cong (Int.add (Int.mul c (Ring.prod env vs))) (Ring.evalAdd env p q)
        _ = c * Ring.prod env vs + Ring.Poly.eval env p + Ring.Poly.eval env q :=
          Eq.flipped (Int.addAssoc (Int.mul c (Ring.prod env vs)) (Ring.Poly.eval env p) (Ring.Poly.eval env q))

theorem Ring.evalScale ∀ (env: Ring.Env) (c: Int) (vs: List Nat) (q: List Ring.Mono):
    Ring.Poly.eval env (Ring.scale c vs q) = Int.mul (Int.mul c (Ring.prod env vs)) (Ring.Poly.eval env q) :=
  match q with
    | [] => Eq.flipped (Int.mulZero (Int.mul c (Ring.prod env vs)))
    | [MkMono d ws, ..q] =>
      calc Ring.Poly.eval env (Ring.insert (c * d) (Ring.mulVars vs ws) (Ring.scale c vs q))
        _ = c * d * Ring.prod env (Ring.mulVars vs ws) + Ring.Poly.eval env (Ring.scale c vs q) :=
          Ring.evalInsert env (Int.mul c d) (Ring.mulVars vs ws) (Ring.scale c vs q)
        _ = c * Ring.prod env vs * (d * Ring.prod env ws) + Ring.Poly.eval env (Ring.scale c vs q) :=
          Eq.cong
            (t => Int.add t (Ring.Poly.eval env (Ring.scale c vs q)))
            (Eq.trans
              (Eq.cong (Int.mul (Int.mul c d)) (Ring.prodMulVars env vs ws))
              (Ring.mulMulSwap c d (Ring.prod env vs) (Ring.prod env ws)))
        _ = c * Ring.prod env vs * (d * Ring.prod env ws) + (c * Ring.prod env vs * Ring.Poly.eval env q) :=
          Eq.cong
            (Int.add (Int.mul (Int.mul c (Ring.prod env vs)) (Int.mul d (Ring.prod env ws))))
            (Ring.evalScale env c vs q)
        _ = c * Ring.prod env vs * (d * Ring.prod env ws + Ring.Poly.eval env q) :=
          Eq.flipped
            (Int.mulDistribLeft (Int.mul c (Ring.prod env vs)) (Int.mul d (Ring.prod env ws)) (Ring.Poly.eval env q))

theorem Ring.evalMul ∀ (env: Ring.Env) (p q: List Ring.Mono):
    Ring.Poly.eval env (Ring.mul p q) = Int.mul (Ring.Poly.eval env p) (Ring.Poly.eval env q) :=
  match p with
    | [] => Eq.flipped (Int.zeroMul (Ring.Poly.eval env q))
    | [MkMono c vs, ..p] =>
      calc Ring.Poly.eval env (Ring.add (Ring.scale c vs q) (Ring.mul p q))
        _ = Ring.Poly.eval env (Ring.scale c vs q) + Ring.Poly.eval env (Ring.mul p q) :=
          Ring.evalAdd env (Ring.scale c vs q) (Ring.mul p q)
        _ = c * Ring.prod env vs * Ring.Poly.eval env q + (Ring.Poly.eval env p * Ring.Poly.eval env q) :=
          Int.addCong (Ring.evalScale env c vs q) (Ring.evalMul env p q)
        _ = (c * Ring.prod env vs + Ring.Poly.eval env p) * Ring.Poly.eval env q :=
          Eq.flipped (Int.mulDistribRight (Int.mul c (Ring.prod env vs)) (Ring.Poly.eval env p) (Ring.Poly.eval env q))

theorem Ring.evalNeg ∀ (env: Ring.Env) (p: List Ring.Mono):
    Ring.Poly.eval env (Ring.neg p) = Int.neg (Ring.Poly.eval env p) :=
  Eq.trans (Ring.evalScale env (NegSucc 0) [] p) (Int.negOneMul (Ring.Poly.eval env p))

theorem Ring.evalConst ∀ (env: Ring.Env) (c: Int): Ring.Poly.eval env (Ring.const c) = c :=
  calc Ring.Poly.eval env (Ring.const c)
    _ = Int.add (Int.mul c (Ring.prod env [])) (Ring.Poly.eval env []) := Ring.evalCons env c [] []
    _ = Int.mul c (OfNat 1) := Int.addZero (Int.mul c (OfNat 1))
    _ = c := Int.mulOne c

theorem Ring.evalSingle ∀ (env: Ring.Env) (v: Nat): Ring.Poly.eval env (Ring.single v) = Ring.var env v :=
  calc 1 * (Ring.var env v * 1) + 0
    _ = 1 * (Ring.var env v * 1) := Int.addZero (Int.mul (OfNat 1) (Int.mul (Ring.var env v) (OfNat 1)))
    _ = Ring.var env v * 1 := Int.oneMul (Int.mul (Ring.var env v) (OfNat 1))
    _ = Ring.var env v := Int.mulOne (Ring.var env v)

-- The normal form of a side means the side.

theorem Ring.NExpr.sound ∀ (env: Ring.Env) (e: Ring.NExpr):
    Ring.Poly.eval env (Ring.NExpr.poly e) = OfNat (Ring.NExpr.eval env e) :=
  match e with
    | NAtom i =>
      Eq.trans (Ring.evalSingle env (Ring.twice i)) (Ring.lookupNat i (Ring.Env.nats env) (Ring.Env.ints env))
    | NNum n => Ring.evalConst env (OfNat n)
    | NAdd a b =>
      Eq.trans
        (Ring.evalAdd env (Ring.NExpr.poly a) (Ring.NExpr.poly b))
        (Int.addCong (Ring.NExpr.sound env a) (Ring.NExpr.sound env b))
    | NMul a b =>
      Eq.trans
        (Ring.evalMul env (Ring.NExpr.poly a) (Ring.NExpr.poly b))
        (Int.mulCong (Ring.NExpr.sound env a) (Ring.NExpr.sound env b))
    | NSucc a =>
      calc Ring.Poly.eval env (Ring.add a.poly (Ring.const 1))
        _ = Ring.Poly.eval env a.poly + Ring.Poly.eval env (Ring.const 1) :=
          Ring.evalAdd env (Ring.NExpr.poly a) (Ring.const (OfNat 1))
        _ = (Ring.NExpr.eval env a + 1).toInt := Int.addCong (Ring.NExpr.sound env a) (Ring.evalConst env (OfNat 1))
        _ = (Ring.NExpr.eval env a + 1).toInt := Eq.cong OfNat (Ring.natAddOne (Ring.NExpr.eval env a))

theorem Ring.ZExpr.sound ∀ (env: Ring.Env) (e: Ring.ZExpr):
    Ring.Poly.eval env (Ring.ZExpr.poly e) = Ring.ZExpr.eval env e :=
  match e with
    | ZAtom i =>
      Eq.trans (Ring.evalSingle env (Succ (Ring.twice i))) (Ring.lookupInt i (Ring.Env.nats env) (Ring.Env.ints env))
    | ZNum c => Ring.evalConst env c
    | ZAdd a b =>
      Eq.trans
        (Ring.evalAdd env (Ring.ZExpr.poly a) (Ring.ZExpr.poly b))
        (Int.addCong (Ring.ZExpr.sound env a) (Ring.ZExpr.sound env b))
    | ZMul a b =>
      Eq.trans
        (Ring.evalMul env (Ring.ZExpr.poly a) (Ring.ZExpr.poly b))
        (Int.mulCong (Ring.ZExpr.sound env a) (Ring.ZExpr.sound env b))
    | ZNeg a => Eq.trans (Ring.evalNeg env (Ring.ZExpr.poly a)) (Eq.cong Int.neg (Ring.ZExpr.sound env a))
    | ZSub a b =>
      Eq.trans
        (Ring.evalAdd env (Ring.ZExpr.poly a) (Ring.neg (Ring.ZExpr.poly b)))
        (Int.addCong
          (Ring.ZExpr.sound env a)
          (Eq.trans (Ring.evalNeg env (Ring.ZExpr.poly b)) (Eq.cong Int.neg (Ring.ZExpr.sound env b))))
    | ZOfNat e => Ring.NExpr.sound env e
    | ZNegSucc e =>
      Eq.trans
        (Ring.evalNeg env (Ring.add (Ring.NExpr.poly e) (Ring.const (OfNat 1))))
        (Eq.cong Int.neg
          (calc Ring.Poly.eval env (Ring.add e.poly (Ring.const 1))
            _ = Ring.Poly.eval env e.poly + Ring.Poly.eval env (Ring.const 1) :=
              Ring.evalAdd env (Ring.NExpr.poly e) (Ring.const (OfNat 1))
            _ = (Ring.NExpr.eval env e + 1).toInt := Int.addCong (Ring.NExpr.sound env e) (Ring.evalConst env (OfNat 1))
            _ = (Ring.NExpr.eval env e + 1).toInt := Eq.cong OfNat (Ring.natAddOne (Ring.NExpr.eval env e))))

-- Equal normal forms, equal sides: what `algebra` applies, with `byComputing` for `ok`.

theorem Ring.proveNat ∀ (env: Ring.Env) (a b: Ring.NExpr)
    (ok: Ring.NExpr.poly a = Ring.NExpr.poly b):
    Ring.NExpr.eval env a = Ring.NExpr.eval env b :=
  Int.ofNatInjective
    (Ring.NExpr.eval env a)
    (Ring.NExpr.eval env b)
    (calc OfNat (Ring.NExpr.eval env a)
      _ = Ring.Poly.eval env (Ring.NExpr.poly a) := (Ring.NExpr.sound env a).flipped
      _ = Ring.Poly.eval env (Ring.NExpr.poly b) := Eq.cong (Ring.Poly.eval env) ok
      _ = OfNat (Ring.NExpr.eval env b) := Ring.NExpr.sound env b)

theorem Ring.proveInt ∀ (env: Ring.Env) (a b: Ring.ZExpr)
    (ok: Ring.ZExpr.poly a = Ring.ZExpr.poly b):
    Ring.ZExpr.eval env a = Ring.ZExpr.eval env b :=
  calc Ring.ZExpr.eval env a
    _ = Ring.Poly.eval env (Ring.ZExpr.poly a) := (Ring.ZExpr.sound env a).flipped
    _ = Ring.Poly.eval env (Ring.ZExpr.poly b) := Eq.cong (Ring.Poly.eval env) ok
    _ = Ring.ZExpr.eval env b := Ring.ZExpr.sound env b

-- With hypotheses `l1 = r1`, ...: `a + (r1 + ...) = b + (l1 + ...)` as
-- polynomials, and the two sums are equal, so `a = b` (`algebra [h1, ...]`).
-- A hypothesis that has to go the other way round is given as `r = l`, by
-- `Ring.flipNat` or `Ring.flipInt`.

theorem Ring.flipNat ∀ (l r: Nat) (h: l = r): r = l := h.flipped

theorem Ring.flipInt ∀ (l r: Int) (h: l = r): r = l := h.flipped

--| A hypothesis with a coefficient, `algebra [c * h]`: `c * l = c * r`, so the
--| sides checked are `a + (c * r + ...)` and `b + (c * l + ...)`, that is,
--| `a - b` is the combination `c * (l - r) + ...`.
theorem Ring.scaleNat ∀ (c l r: Nat) (h: l = r): c * l = c * r := Eq.cong (Nat.mul c) h

theorem Ring.scaleInt ∀ (c l r: Int) (h: l = r): Int.mul c l = Int.mul c r := Eq.cong (Int.mul c) h

--| A subtraction that `algebra` can do: what it leaves, `c`, where `a` is `c`
--| more than `b`. So `(h + k) - h` is `k`, which `rewrite` makes of a `q - h`
--| when it puts `h + k` for `q`.
theorem Ring.subNat ∀ (a b c: Nat) (h: a = c + b): a - b = c := (Eq.cong (n => n - b) h).trans (Nat.addSub c b)

theorem Ring.NExpr.sidesAgree ∀ (env: Ring.Env) (hs: List (Pair Ring.NExpr Ring.NExpr)) (h: Ring.NExpr.allHold env hs):
    Ring.NExpr.eval env (Ring.NExpr.lefts hs) = Ring.NExpr.eval env (Ring.NExpr.rights hs) :=
  match hs with
    | [] => byComputing
    | [MkPair l r, ..hs] =>
      Eq.trans
        (Eq.cong (t => t + Ring.NExpr.eval env (Ring.NExpr.lefts hs)) h.left)
        (Eq.cong (Nat.add (Ring.NExpr.eval env r)) (Ring.NExpr.sidesAgree env hs h.right))

theorem Ring.ZExpr.sidesAgree ∀ (env: Ring.Env) (hs: List (Pair Ring.ZExpr Ring.ZExpr)) (h: Ring.ZExpr.allHold env hs):
    Ring.ZExpr.eval env (Ring.ZExpr.lefts hs) = Ring.ZExpr.eval env (Ring.ZExpr.rights hs) :=
  match hs with
    | [] => byComputing
    | [MkPair l r, ..hs] => Int.addCong h.left (Ring.ZExpr.sidesAgree env hs h.right)

theorem Ring.proveNatWith ∀ (env: Ring.Env) (a b: Ring.NExpr) (hs: List (Pair Ring.NExpr Ring.NExpr))
    (ok: Ring.NExpr.poly (NAdd a (Ring.NExpr.rights hs)) = Ring.NExpr.poly (NAdd b (Ring.NExpr.lefts hs)))
    (h: Ring.NExpr.allHold env hs):
    Ring.NExpr.eval env a = Ring.NExpr.eval env b :=
  Ring.natAddRightCancel
    (Ring.NExpr.eval env a)
    (Ring.NExpr.eval env b)
    (Ring.NExpr.eval env (Ring.NExpr.rights hs))
    (Eq.trans
      (Ring.proveNat env (NAdd a (Ring.NExpr.rights hs)) (NAdd b (Ring.NExpr.lefts hs)) ok)
      (Eq.cong (Nat.add (Ring.NExpr.eval env b)) (Ring.NExpr.sidesAgree env hs h)))

theorem Ring.proveIntWith ∀ (env: Ring.Env) (a b: Ring.ZExpr) (hs: List (Pair Ring.ZExpr Ring.ZExpr))
    (ok: Ring.ZExpr.poly (ZAdd a (Ring.ZExpr.rights hs)) = Ring.ZExpr.poly (ZAdd b (Ring.ZExpr.lefts hs)))
    (h: Ring.ZExpr.allHold env hs):
    Ring.ZExpr.eval env a = Ring.ZExpr.eval env b :=
  Ring.addRightCancel
    (Ring.ZExpr.eval env a)
    (Ring.ZExpr.eval env b)
    (Ring.ZExpr.eval env (Ring.ZExpr.rights hs))
    (Eq.trans
      (Ring.proveInt env (ZAdd a (Ring.ZExpr.rights hs)) (ZAdd b (Ring.ZExpr.lefts hs)) ok)
      (Eq.cong (Int.add (Ring.ZExpr.eval env b)) (Ring.ZExpr.sidesAgree env hs h)))

--| Hand-written uses, as `algebra` writes them: `x * (y + 1) = x + y * x`, and
--| `(a + b) * (a - b) = a * a - b * b` at `Int`.
theorem Ring.proveNatExample ∀ (x y: Nat): x * (y + 1) = x + y * x :=
  Ring.proveNat
    (MkEnv [x, y] [])
    (NMul (NAtom 0) (NAdd (NAtom 1) (NNum 1)))
    (NAdd (NAtom 0) (NMul (NAtom 1) (NAtom 0)))
    byComputing

theorem Ring.proveIntExample ∀ (a b: Int): (a + b) * (a - b) = a * a - b * b :=
  Ring.proveInt
    (MkEnv [] [a, b])
    (ZMul (ZAdd (ZAtom 0) (ZAtom 1)) (ZSub (ZAtom 0) (ZAtom 1)))
    (ZSub (ZMul (ZAtom 0) (ZAtom 0)) (ZMul (ZAtom 1) (ZAtom 1)))
    byComputing

--| `h: p + p + n = n * n` gives `(n + p) + (n + p) + Succ n = Succ n * Succ n`
--| ([`List.pairsStep`]).
theorem Ring.proveNatWithExample ∀ (n p: Nat) (h: p + p + n = n * n): (n + p) + (n + p) + Succ n = Succ n * Succ n :=
  Ring.proveNatWith
    (MkEnv [n, p] [])
    (NAdd (NAdd (NAdd (NAtom 0) (NAtom 1)) (NAdd (NAtom 0) (NAtom 1))) (NSucc (NAtom 0)))
    (NMul (NSucc (NAtom 0)) (NSucc (NAtom 0)))
    [MkPair (NAdd (NAdd (NAtom 1) (NAtom 1)) (NAtom 0)) (NMul (NAtom 0) (NAtom 0))]
    byComputing
    (Both h Trivial)

--| `h: a = 2 * b` times 4 gives `4 * a = 8 * b` (`algebra [4 * h]`).
theorem Ring.proveIntScaledExample ∀ (a b: Int) (h: a = 2 * b): 4 * a = 8 * b :=
  Ring.proveIntWith
    (MkEnv [] [a, b])
    (ZMul (ZNum 4) (ZAtom 0))
    (ZMul (ZNum 8) (ZAtom 1))
    [MkPair (ZMul (ZNum 4) (ZAtom 0)) (ZMul (ZNum 4) (ZMul (ZNum 2) (ZAtom 1)))]
    byComputing
    (Both (Ring.scaleInt 4 a (2 * b) h) Trivial)
