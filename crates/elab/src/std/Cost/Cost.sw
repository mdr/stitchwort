--| Bounds on how a cost grows, as `O(…)` is used in the docs
--| (docs/proposals/cost-bounds.md, D3876). `Cost.O g` is the set of
--| functions that grow no faster than `g`: `t ∈ O(g)` says some `c` and
--| `d` make `t x ≤ c * g x + d` for every `x`. It promises no constants,
--| so a library can change them without breaking its callers; the `+ d`
--| makes "for large enough `x`" unnecessary.
--|
--| A theorem says a time function is in one with the statement
--| `f.time ∈ O(n * n) where n := xs.length`, which names the sizes the
--| bound is in (docs/syntax.md, "Time bounds"). The lemmas here combine
--| bounds without unfolding them: `Cost.ofLe` from an explicit bound,
--| `Cost.trans` for inclusion (`O(n) ⊆ O(n * n)` is `Cost.ofPointwise`),
--| `Cost.add` and `Cost.addMax` for sums, `Cost.scale` for a constant
--| factor, `Cost.compose` for a size map, and `Cost.comp` for a larger
--| size under a monotone bound `g` (`Nat.log2` by `Nat.log2Mono`).

--| The functions on `s` that grow no faster than `g`: `t ∈ O(g)`, which is
--| `Cost.O g t`, holds when some `c` and `d` make `t x ≤ c * g x + d` for
--| every `x`. `s` is the arguments a bound is about, so a bound in several
--| sizes is one `g` over them all.
def Cost.O [s: Type] (g t: s → Nat): Prop := ∃ (c d: Nat) => ∀ (x: s) => t x ≤ c * g x + d

--| `c * a ≤ c * b` from `a ≤ b`.
theorem Cost.mulLe ∀ (c a b: Nat) (h: a ≤ b): c * a ≤ c * b := calc c * a
  _ = a * c := Nat.mulComm c a
  _ ≤ b * c := Nat.leMulRight a b c h
  _ = c * b := Nat.mulComm b c

--| An explicit bound gives an `O`: an exact count, or one bounded by a
--| polynomial, is in `O` of that polynomial.
theorem Cost.ofLe ∀ [s: Type] (g t: s → Nat) (c d: Nat) (h: ∀ (x: s) => t x ≤ c * g x + d): Cost.O g t :=
  Witness c (Witness d h)

--| A function at most another is in `O` of it: `n ∈ O(n * n)`, and every
--| function is in its own `O`.
theorem Cost.ofPointwise ∀ [s: Type] (g t: s → Nat) (h: ∀ (x: s) => t x ≤ g x): Cost.O g t :=
  Cost.ofLe g t 1 0 (x => arithmetic [h x])

--| A function is in its own `O`.
theorem Cost.refl ∀ [s: Type] (g: s → Nat): Cost.O g g := Cost.ofPointwise g g (x => Nat.leRefl (g x))

--| A constant is in every `O`: `O(1) ⊆ O(g)`.
theorem Cost.const ∀ [s: Type] (g: s → Nat) (k: Nat): Cost.O g (x => k) := Cost.ofLe g (x => k) 0 k (x => arithmetic)

--| A number is at most its square.
theorem Cost.leSquare ∀ (n: Nat): n ≤ n * n := match n with
  | Zero => byComputing
  | Succ m => Nat.leMulPos (Succ m) (Succ m) (arithmetic)

--| `O(n) ⊆ O(n * n)`: a size is in `O` of its square.
theorem Cost.linearInSquare ∀ [s: Type] (n: s → Nat): Cost.O (x => n x * n x) n :=
  Cost.ofPointwise (x => n x * n x) n (x => Cost.leSquare (n x))

--| Inclusion: in `O(g)`, with `g` in `O(h)`, is in `O(h)`.
theorem Cost.trans ∀ [s: Type] (h g t: s → Nat) (tg: Cost.O g t) (gh: Cost.O h g): Cost.O h t :=
  Exists.elim tg (c rest =>
    Exists.elim rest (d bound =>
      Exists.elim gh (c2 rest2 =>
        Exists.elim rest2 (d2 bound2 =>
          Cost.ofLe h t (c * c2) (c * d2 + d) (x =>
            let step := Cost.mulLe c (g x) (c2 * h x + d2) (bound2 x)
            let spread: c * (c2 * h x + d2) = c * c2 * h x + c * d2 := algebra
            arithmetic [bound x, step, spread])))))

--| A function below one in `O(g)` is in `O(g)`.
theorem Cost.mono ∀ [s: Type] (g t u: s → Nat) (h: Cost.O g t) (le: ∀ (x: s) => u x ≤ t x): Cost.O g u :=
  Cost.trans g t u (Cost.ofPointwise t u le) h

--| A sum of two functions in `O(g)` is in `O(g)`.
theorem Cost.add ∀ [s: Type] (g t u: s → Nat) (ht: Cost.O g t) (hu: Cost.O g u): Cost.O g (x => t x + u x) :=
  Exists.elim ht (c rest =>
    Exists.elim rest (d bound =>
      Exists.elim hu (c2 rest2 =>
        Exists.elim rest2 (d2 bound2 =>
          Cost.ofLe g (x => t x + u x) (c + c2) (d + d2) (x =>
            let spread: (c + c2) * g x = c * g x + c2 * g x := algebra
            arithmetic [bound x, bound2 x, spread])))))

--| A sum is in `O` of the sum of the bounds: `O(f) + O(g) ⊆ O(f + g)`.
theorem Cost.addSum ∀ [s: Type] (f g t u: s → Nat)
    (ht: Cost.O f t)
    (hu: Cost.O g u):
    Cost.O (x => f x + g x) (x => t x + u x) :=
  let fs := Cost.ofPointwise (x => f x + g x) f (x => Nat.leAddRight (f x) (g x))
  let gs := Cost.ofPointwise (x => f x + g x) g (x => Nat.leAddLeft (f x) (g x))
  Cost.add (x => f x + g x) t u (Cost.trans (x => f x + g x) f t ht fs) (Cost.trans (x => f x + g x) g u hu gs)

--| A sum is in `O` of the larger bound: `O(f) + O(g) ⊆ O(max f g)`.
theorem Cost.addMax ∀ [s: Type] (f g t u: s → Nat)
    (ht: Cost.O f t)
    (hu: Cost.O g u):
    Cost.O (x => Nat.max (f x) (g x)) (x => t x + u x) :=
  let fm := Cost.ofPointwise (x => Nat.max (f x) (g x)) f (x => Nat.leMaxLeft (f x) (g x))
  let gm := Cost.ofPointwise (x => Nat.max (f x) (g x)) g (x => Nat.leMaxRight (f x) (g x))
  Cost.add
    (x => Nat.max (f x) (g x))
    t
    u
    (Cost.trans (x => Nat.max (f x) (g x)) f t ht fm)
    (Cost.trans (x => Nat.max (f x) (g x)) g u hu gm)

--| A constant factor doesn't change the `O`: `k * t` is in `O(g)` with `t`.
theorem Cost.scale ∀ [s: Type] (g t: s → Nat) (k: Nat) (h: Cost.O g t): Cost.O g (x => k * t x) :=
  Exists.elim h (c rest =>
    Exists.elim rest (d bound =>
      Cost.ofLe g (x => k * t x) (k * c) (k * d) (x =>
        let step := Cost.mulLe k (t x) (c * g x + d) (bound x)
        let spread: k * (c * g x + d) = k * c * g x + k * d := algebra
        arithmetic [step, spread])))

--| A constant factor in the bound can be dropped: `O(k * g) ⊆ O(g)`.
theorem Cost.unscale ∀ [s: Type] (g t: s → Nat) (k: Nat) (h: Cost.O (x => k * g x) t): Cost.O g t :=
  Cost.trans g (x => k * g x) t h (Cost.scale g g k (Cost.refl g))

--| A bound carries through a size map: with `t ∈ O(g)` on sizes, the
--| function `y => t (size y)` on what is measured is in `O(y => g (size
--| y))`.
theorem Cost.compose ∀ [r s: Type] (g t: s → Nat) (size: r → s)
    (h: Cost.O g t):
    Cost.O (y => g (size y)) (y => t (size y)) :=
  Exists.elim h (c rest =>
    Exists.elim rest (d bound => Cost.ofLe (y => g (size y)) (y => t (size y)) c d (y => bound (size y))))

--| Composition with a monotone bound: when `g` never shrinks as its
--| argument grows, and one size is at most another, `O(g ∘ small) ⊆ O(g
--| ∘ large)`. So a bound in `n` holds in any size at least `n`.
theorem Cost.comp ∀ [r: Type] (g: Nat → Nat) (t small large: r → Nat)
    (mono: ∀ (a b: Nat) => a ≤ b → g a ≤ g b)
    (le: ∀ (y: r) => small y ≤ large y)
    (h: Cost.O (y => g (small y)) t):
    Cost.O (y => g (large y)) t :=
  Cost.trans
    (y => g (large y))
    (y => g (small y))
    t
    h
    (Cost.ofPointwise (y => g (large y)) (y => g (small y)) (y => mono (small y) (large y) (le y)))

--| A bound `n * (n.log2 + 1)` is a bound `n * n.log2`: the `+ 1` only guards
--| the sizes 0 and 1 (`Nat.mulLog2SuccLe`), so it doesn't change the class.
theorem Cost.logLinearOfSucc ∀ [s: Type] (size t: s → Nat)
    (h: Cost.O (x => size x * (Nat.log2 (size x) + 1)) t):
    Cost.O (x => size x * Nat.log2 (size x)) t :=
  Cost.trans _ _ _ h (Cost.ofLe _ _ 2 1 (x => Nat.mulLog2SuccLe (size x)))
