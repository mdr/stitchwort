--| Equality lemmas ([`Eq.cong`], [`Eq.cong2`], [`Eq.flipped`], [`Eq.trans`])
--| and the facts that different constructors are different.
-- Loaded with the core: `calc` and `deriving` write `Eq.flipped` and `Eq.trans` in
-- full, and every decision procedure after this uses them
-- (docs/proposals/prelude-slim.md §2.1).

--| Equality lemmas, all built from `J`.

theorem Eq.cong ∀ (f: a → b) [x y: a] (p: x = y): f x = f y := J (y' p' => f x = f y') byComputing p

--| Congruence in two arguments: equal arguments give equal results,
--| `Eq.cong2 Nat.add p q: Nat.add a b = Nat.add a2 b2` from `p: a = a2` and
--| `q: b = b2`.
--| For one argument of a function of several, use `Eq.cong` with the
--| others fixed: `Eq.cong (t => f t y) p`.
theorem Eq.cong2 ∀ (f: a → b → c) [x1 x2: a] [y1 y2: b] (p: x1 = x2) (q: y1 = y2): f x1 y1 = f x2 y2 :=
  J (x' p' => f x1 y1 = f x' y2) (Eq.cong (f x1) q) p

theorem Eq.flipped ∀ [x y: a] (p: x = y): y = x := J (y' p' => y' = x) byComputing p

theorem Eq.trans ∀ [x y z: a] (p: x = y) (q: y = z): x = z := J (z' q' => x = z') p q

--| Moves a fact along an equation: from `h: x = y` and a fact about `x`, the
--| same fact about `y`. `motive` says what the fact is about, as a function
--| of the value: `Eq.subst (n => n < 10) h fact`. Use it in place of `J` when
--| `rewrite` runs out of budget; unlike `J`'s motive it takes no proof
--| argument, and the equation comes before the fact. Elaboration cannot
--| find `motive` from the types (it would need higher-order unification), so
--| it is always written out.
theorem Eq.subst ∀ (motive: a → Prop) [x y: a] (h: x = y) (fact: motive x): motive y := J (y' p' => motive y') fact h

--| An isomorphism between `a` and `b` (`import Std (Iso)`): two types with
--| the same values, a way across and a way back that lose nothing. `to` and
--| `from` are inverse, in both orders (`fromTo`, `toFrom`). Every record,
--| and every type with one constructor, whose fields are all data has one
--| with the tuple of its fields, generated: `Point.iso: Iso Point (Rat,
--| Rat)` for `type Point = { x: Rat, y: Rat }`. `Add.transport` and the
--| other `transport` functions carry instances along one (`std/Iso`).
-- In the core because each of those `T.iso` is one (`derive.rs`, D4016);
-- the types declared before it here get none. `Iso.flipped` is here too:
-- in a library file, every dot call `.flipped` whose receiver's type isn't
-- known where it's written (an equation's proof, mostly) would load that
-- file, since `Iso`'s namespace is now the core's (std-library.md's
-- `DotTarget`). `Iso.refl` and `Iso.then` stay in `std/Iso`: `.then` and
-- `.refl` are rare.
type Iso (a b: Type) = {
  to: a → b,
  from: b → a,
  fromTo: ∀ (x: a) => from (to x) = x,
  toFrom: ∀ (y: b) => to (from y) = y
}

--| The isomorphism the other way round.
def Iso.flipped (iso: Iso a b): Iso b a := { to = iso.from, from = iso.to, fromTo = iso.toFrom, toFrom = iso.fromTo }

-- Different constructors are different. Each proof transports along the
-- equation into a family that's `Unit` at one constructor and `Void` at the other.

--| `Unit` (true) for 0 and `Void` (false) for any other number: how `0 ≠ n + 1` is proved.
def Nat.IsZero: (n: Nat) → Prop
  | Zero => Unit
  | Succ _ => Void

theorem Nat.zeroNotSucc ∀ (n: Nat): 0 ≠ Succ n
  | p => J (y q => Nat.IsZero y) Trivial p

theorem Nat.succNotZero ∀ (n: Nat): Succ n ≠ 0
  | p => Nat.zeroNotSucc n p.flipped

theorem Nat.succInjective ∀ [m n: Nat] (p: Succ m = Succ n): m = n := Eq.cong Nat.pred p

--| `Unit` (true) for `False` and `Void` (false) for `True`: how `False ≠ True` is proved.
def Bool.IsFalse: (b: Bool) → Prop
  | False => Unit
  | True => Void

--| `False` isn't `True`. Written as an absurd pattern: an equation between two
--| different constructors has no proofs, so `()` matches it with nothing to return.
theorem Bool.falseNotTrue: False ≠ True
  | ()

--| Whether two numbers are equal, as a `Bool`.
@[tailrec]
def Nat.equal: (m: Nat) → (n: Nat) → Bool
  | Zero, Zero => True
  | Zero, Succ _ => False
  | Succ _, Zero => False
  | Succ m, Succ n => Nat.equal m n

theorem Nat.equalRefl ∀ (n: Nat): Nat.equal n n = True := match n with
  | Zero => byComputing
  | Succ n => Nat.equalRefl n

--| Numbers that [`Nat.equal`] says are equal are equal.
theorem Nat.equalSound ∀ (m n: Nat) (h: Nat.equal m n = True): m = n := match m, n with
  | Zero, Zero => byComputing
  | Succ m, Succ n => Eq.cong Succ (Nat.equalSound m n h)

--| Numbers that [`Nat.equal`] says differ are different.
theorem Nat.equalFalse ∀ (m n: Nat) (h: Nat.equal m n = False): m ≠ n
  | p => Bool.falseNotTrue (Eq.trans h.flipped (J (y q => Nat.equal m y = True) (Nat.equalRefl m) p))

--| `Nat.equal` (what `m == n` is on `Nat`) reads as `m = n`, and as `m ≠ n`
--| when it is `False`.
@[reading]
theorem Nat.equalReads ∀ (m n: Nat): Nat.equal m n ↔ m = n :=
  { forward = Nat.equalSound m n, backward = h => J (y q => Nat.equal m y = True) (Nat.equalRefl m) h }

@[reading]
theorem Nat.equalReadsFalse ∀ (m n: Nat): Nat.equal m n = False ↔ m ≠ n := {
  forward = Nat.equalFalse m n,
  backward = h =>
    match c: Nat.equal m n with
      | True => Void.impossible (h (Nat.equalSound m n c))
      | False => byComputing
}

--| `Nat.leq m n` (what `m <= n` is on `Nat`, and `m < n` and the other
--| comparisons through it) reads as `m ≤ n`. The proposition is itself defined
--| as this test being `True`, so the reading is the identity.
@[reading]
theorem Nat.leqReads ∀ (m n: Nat): Nat.leq m n ↔ Nat.LessEq m n := { forward = h => h, backward = h => h }

--| `Nat.leq m n` is `False` exactly when `n` is below `m`: `(x <= y) = False`
--| reads as `y < x`, and `(x < y) = False` as `y < x + 1`, which is `y ≤ x`.
@[reading]
theorem Nat.leqReadsFalse ∀ (m n: Nat): Nat.leq m n = False ↔ Nat.LessThan n m := match m, n with
  | Zero, n => { forward = h => (Bool.trueNotFalse h).impossible, backward = h => (Bool.falseNotTrue h).impossible }
  | Succ m, Zero => { forward = h => byComputing, backward = h => byComputing }
  | Succ m, Succ n =>
    { forward = h => Iff.forward (Nat.leqReadsFalse m n) h, backward = h => Iff.backward (Nat.leqReadsFalse m n) h }

--| `&&`, `||` and `not` read as the connectives
--| (docs/proposals/bool-as-proposition.md §5): a fact `(a && b) = True` is
--| taken apart and built like `a ∧ b` (`match h with | Both l r`), and
--| `h.read` is `a ∧ b`. Each `= False` has its own reading.
@[reading]
@[allow "method-section"] -- kept as the lambda: the section elaborates to another term and moves the theorem's pinned hash
theorem Bool.andReads ∀ (a b: Bool): (a && b) = True ↔ a ∧ b := match a with
  | True => { forward = h => Both byComputing h, backward = h => h.right }
  | False => { forward = h => (Bool.falseNotTrue h).impossible, backward = h => h.left }

@[reading]
theorem Bool.andReadsFalse ∀ (a b: Bool): (a && b) = False ↔ a = False ∨ b = False := match a with
  | True => {
    forward = h => Inr h,
    backward = match
      | Inl t => (Bool.falseNotTrue t.flipped).impossible
      | Inr f => f
  }
  | False => { forward = h => Inl byComputing, backward = h => byComputing }

@[reading]
theorem Bool.orReads ∀ (a b: Bool): (a || b) = True ↔ a ∨ b := match a with
  | True => { forward = h => Inl byComputing, backward = h => byComputing }
  | False => {
    forward = h => Inr h,
    backward = match
      | Inl f => (Bool.falseNotTrue f).impossible
      | Inr t => t
  }

@[reading]
@[allow "method-section"] -- kept as the lambda: the section elaborates to another term and moves the theorem's pinned hash
theorem Bool.orReadsFalse ∀ (a b: Bool): (a || b) = False ↔ a = False ∧ b = False := match a with
  | True => { forward = h => (Bool.falseNotTrue h.flipped).impossible, backward = h => h.left }
  | False => { forward = h => Both byComputing h, backward = h => h.right }

@[reading]
theorem Bool.notReads ∀ (a: Bool): Bool.not a = True ↔ a = False := match a with
  | True =>
    { forward = h => (Bool.falseNotTrue h).impossible, backward = h => (Bool.falseNotTrue h.flipped).impossible }
  | False => { forward = h => byComputing, backward = h => byComputing }

@[reading]
theorem Bool.notReadsFalse ∀ (a: Bool): Bool.not a = False ↔ a = True := match a with
  | True => { forward = h => byComputing, backward = h => byComputing }
  | False =>
    { forward = h => (Bool.falseNotTrue h.flipped).impossible, backward = h => (Bool.falseNotTrue h).impossible }

-- Function extensionality, [`Quot.funext`], from the kernel's quotient rules
-- (docs/proposals/map-equality.md §8.7). It is in the core so that the
-- congruence lemmas `decreasing` looks for beside `Effect.bind` and its
-- relatives can use it; `std/Quot/Quot.sw` has the rest of the quotient
-- lemmas.

--| Two functions agree at every input.
def Quot.Pointwise (a: Type) (b: a → Type) (f g: (x: a) → b x): Prop := ∀ (x: a) => f x = g x

--| Functions, with two identified when they agree at every input.
def Quot.Functions (a: Type) (b: a → Type): Type := Quot ((x: a) → b x) (Quot.Pointwise a b)

--| The class of functions `q` at the input `x`: agreeing functions agree there.
def Quot.evalAt (a: Type) (b: a → Type) (q: Quot.Functions a b) (x: a): b x :=
  Quot.lift [b := b x] (f => f x) (f g same => same x) q

--| A function back from a class of functions. On `Quot.mk f` it computes to
--| `x => f x`, which is `f` (functions are equal to their eta-expansions).
def Quot.rebuild (a: Type) (b: a → Type) (q: Quot.Functions a b): (x: a) → b x := x => Quot.evalAt a b q x

--| Functions that agree at every input are equal. The only axiom it uses is
--| `Quot.sound` (`stitchwort axioms Std.Quot.funext` lists it).
-- `Quot.sound` says the classes of `f` and `g` are equal, and rebuilding a
-- function from each class gives back `f` and `g`.
theorem Quot.funext ∀ (a: Type) (b: a → Type) (f g: (x: a) → b x) (h: ∀ (x: a) => f x = g x): f = g :=
  Eq.cong (Quot.rebuild a b) (Quot.sound [x := f] [y := g] h)
