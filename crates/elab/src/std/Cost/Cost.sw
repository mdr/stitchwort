--| Bounds on how a cost grows, as `O(…)` is used in the docs
--| (docs/proposals/cost-bounds.md, D3876). `t ∈ O(g)` says `t` is at most
--| a constant times `g + 1`, on every input (`Cost.iffOneConstant`). It
--| promises no constants, so a library can change them without breaking
--| its callers. The `+ 1` is what lets a bound be written `O(n)` or
--| `O(n * log2 n)` for a function that costs a call on the empty input,
--| and makes "for large enough `x`" unnecessary: where `g` is at least 1
--| from some size on, the bound implies the textbook statement "for all
--| large enough inputs, at most a constant times `g`" (`Cost.threshold`;
--| `Cost.ofThreshold` is the way back, for functions of one number). It is
--| stricter than the textbook on small inputs and in several sizes:
--| `O(n * m)` promises a constant cost wherever `m = 0`. `O(0)` is `O(1)`.
--|
--| Underneath is the strict relation `Cost.Dominates g t`, at most a
--| constant times `g` itself on every input, and `Cost.O g` is
--| `Cost.Dominates` of `g + 1` (`Cost.iffDominates`). The strict relation
--| has the rules a `+ 1` gets in the way of: the product
--| (`Cost.dominatesMul`) and the loop (`Cost.dominatesTimes` for steps of
--| one cost, `Cost.dominatesSumBy` for a step per item). Their forms for
--| `O` carry the `+ 1`: `Cost.mul` (`Cost.mulPositive` drops it for bounds
--| that are never 0), `Cost.times` and `Cost.sumBy`.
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

--| A bound `n * n * (n.log2 + 1)` is a bound `n * n * n.log2`: the `+ 1` only
--| guards the sizes 0 and 1, where `log2` is 0 (`Nat.squareLog2SuccLe`), so
--| it doesn't change the class.
theorem Cost.squareLogOfSucc ∀ [s: Type] (size t: s → Nat)
    (h: Cost.O (x => size x * size x * (Nat.log2 (size x) + 1)) t):
    Cost.O (x => size x * size x * Nat.log2 (size x)) t :=
  Cost.trans _ _ _ h (Cost.ofLe _ _ 2 1 (x => Nat.squareLog2SuccLe (size x)))

--| The functions on `s` that are at most a constant times `g` on every
--| input: `Cost.Dominates g t` holds when some `c` makes `t x ≤ c * g x`
--| for every `x`. This is the strict relation under `Cost.O`, which allows
--| `g + 1` in place of `g` (`Cost.iffDominates`); unlike `Cost.O g`, it
--| makes `t` zero wherever `g` is.
def Cost.Dominates [s: Type] (g t: s → Nat): Prop := ∃ (c: Nat) => ∀ (x: s) => t x ≤ c * g x

--| An explicit constant gives a `Dominates`.
theorem Cost.dominatesOfLe ∀ [s: Type] (g t: s → Nat) (c: Nat) (h: ∀ (x: s) => t x ≤ c * g x): Cost.Dominates g t :=
  Witness c h

--| A function dominates itself.
theorem Cost.dominatesRefl ∀ [s: Type] (g: s → Nat): Cost.Dominates g g := Cost.dominatesOfLe g g 1 (x => arithmetic)

--| Dominated by `g`, with `g` dominated by `h`, is dominated by `h`.
theorem Cost.dominatesTrans ∀ [s: Type] (h g t: s → Nat)
    (tg: Cost.Dominates g t)
    (gh: Cost.Dominates h g):
    Cost.Dominates h t :=
  Exists.elim tg (c bound =>
    Exists.elim gh (c2 bound2 =>
      Cost.dominatesOfLe h t (c * c2) (x =>
        let step := Cost.mulLe c (g x) (c2 * h x) (bound2 x)
        let spread: c * (c2 * h x) = c * c2 * h x := algebra
        arithmetic [bound x, step, spread])))

--| A sum of two functions dominated by `g` is dominated by `g`.
theorem Cost.dominatesAdd ∀ [s: Type] (g t u: s → Nat)
    (ht: Cost.Dominates g t)
    (hu: Cost.Dominates g u):
    Cost.Dominates g (x => t x + u x) :=
  Exists.elim ht (c bound =>
    Exists.elim hu (c2 bound2 =>
      Cost.dominatesOfLe g (x => t x + u x) (c + c2) (x =>
        let spread: (c + c2) * g x = c * g x + c2 * g x := algebra
        arithmetic [bound x, bound2 x, spread])))

--| A sum is dominated by the sum of the bounds.
theorem Cost.dominatesAddSum ∀ [s: Type] (f g t u: s → Nat)
    (ht: Cost.Dominates f t)
    (hu: Cost.Dominates g u):
    Cost.Dominates (x => f x + g x) (x => t x + u x) :=
  Exists.elim ht (c bound =>
    Exists.elim hu (c2 bound2 =>
      Cost.dominatesOfLe (x => f x + g x) (x => t x + u x) (c + c2) (x =>
        let spread: (c + c2) * (f x + g x) = c * f x + c2 * g x + (c * g x + c2 * f x) := algebra
        arithmetic [bound x, bound2 x, spread])))

--| A `Dominates` carries through a size map: with `t` dominated by `g` on
--| sizes, `y => t (size y)` is dominated by `y => g (size y)`.
theorem Cost.dominatesCompose ∀ [r s: Type] (g t: s → Nat) (size: r → s)
    (h: Cost.Dominates g t):
    Cost.Dominates (y => g (size y)) (y => t (size y)) :=
  Exists.elim h (c bound => Cost.dominatesOfLe (y => g (size y)) (y => t (size y)) c (y => bound (size y)))

--| The product rule: a product is dominated by the product of the bounds.
theorem Cost.dominatesMul ∀ [s: Type] (f g t u: s → Nat)
    (ht: Cost.Dominates f t)
    (hu: Cost.Dominates g u):
    Cost.Dominates (x => f x * g x) (x => t x * u x) :=
  Exists.elim ht (c bound =>
    Exists.elim hu (c2 bound2 =>
      Cost.dominatesOfLe (x => f x * g x) (x => t x * u x) (c * c2) (x =>
        let first := Nat.leMulRight (t x) (c * f x) (u x) (bound x)
        let second := Cost.mulLe (c * f x) (u x) (c2 * g x) (bound2 x)
        let spread: c * f x * (c2 * g x) = c * c2 * (f x * g x) := algebra
        arithmetic [first, second, spread])))

--| The loop rule for steps of one cost: `u` steps, each dominated by `g`,
--| are together dominated by `u * g`. The step count `u` may depend on
--| the input.
theorem Cost.dominatesTimes ∀ [s: Type] (g t u: s → Nat)
    (h: Cost.Dominates g t):
    Cost.Dominates (x => u x * g x) (x => u x * t x) :=
  Cost.dominatesMul u g u t (Cost.dominatesRefl u) h

--| A sum over a list keeps an explicit bound on each item, with one
--| constant term per item.
theorem Cost.sumByLe ∀ [s: Type] (g t: s → Nat) (c d: Nat)
    (h: ∀ (x: s) => t x ≤ c * g x + d) (xs: List s):
    xs.sumBy t ≤ c * xs.sumBy g + d * xs.length :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let spread: c * (g x + rest.sumBy g) + d * (rest.length + 1)
        = c * g x + d + (c * rest.sumBy g + d * rest.length) :=
        algebra
      rewrite List.sumByCons rest x t, List.sumByCons rest x g then
        arithmetic [h x, Cost.sumByLe g t c d h rest, spread]

--| The loop rule for a step per item: when each step's cost is dominated
--| by `g` of its item, the loop's cost is dominated by the sum of `g` over
--| the items, whichever items an input `y` gives.
theorem Cost.dominatesSumBy ∀ [r s: Type] (g t: s → Nat) (items: r → List s)
    (h: Cost.Dominates g t):
    Cost.Dominates (y => (items y).sumBy g) (y => (items y).sumBy t) :=
  Exists.elim h (c bound =>
    Cost.dominatesOfLe (y => (items y).sumBy g) (y => (items y).sumBy t) c (y =>
      arithmetic [Cost.sumByLe g t c 0 (x => arithmetic [bound x]) (items y)]))

--| Dominated by `g` is in `O(g)`: the strict relation is the stronger.
theorem Cost.ofDominates ∀ [s: Type] (g t: s → Nat) (h: Cost.Dominates g t): Cost.O g t :=
  Exists.elim h (c bound => Cost.ofLe g t c 0 (x => arithmetic [bound x]))

--| `O(g)` is the strict relation for `g + 1`: `t ∈ O(g)` exactly when `t`
--| is dominated by `g + 1`.
theorem Cost.iffDominates ∀ [s: Type] (g t: s → Nat): Cost.O g t ↔ Cost.Dominates (x => g x + 1) t := {
  forward = h =>
    Exists.elim h (c rest =>
      Exists.elim rest (d bound =>
        Cost.dominatesOfLe (x => g x + 1) t (c + d) (x =>
          let spread: (c + d) * (g x + 1) = c * g x + d + (c + d * g x) := algebra
          arithmetic [bound x, spread]))),
  backward = h =>
    Exists.elim h (c bound =>
      Cost.ofLe g t c c (x =>
        let spread: c * (g x + 1) = c * g x + c := algebra
        arithmetic [bound x, spread]))
}

--| The plain reading of `O`: `t ∈ O(g)` exactly when one constant `c`
--| makes `t x ≤ c * (g x + 1)` for every `x`.
theorem Cost.iffOneConstant ∀ [s: Type] (g t: s → Nat): Cost.O g t ↔ ∃ (c: Nat) => ∀ (x: s) => t x ≤ c * (g x + 1) :=
  Cost.iffDominates g t

--| The product rule for `O`, which needs the `+ 1`s: `O(f) * O(g) ⊆ O((f
--| + 1) * (g + 1))`. Without them it is false: `1 ∈ O(0)` and `n ∈ O(n)`,
--| but their product `n` is not in `O(0 * n)`.
theorem Cost.mul ∀ [s: Type] (f g t u: s → Nat)
    (ht: Cost.O f t)
    (hu: Cost.O g u):
    Cost.O (x => (f x + 1) * (g x + 1)) (x => t x * u x) :=
  Cost.ofDominates
    (x => (f x + 1) * (g x + 1))
    (x => t x * u x)
    (Cost.dominatesMul
      (x => f x + 1)
      (x => g x + 1)
      t
      u
      ((Cost.iffDominates f t).forward ht)
      ((Cost.iffDominates g u).forward hu))

--| The product rule as usually written, for bounds that are never 0:
--| `O(f) * O(g) ⊆ O(f * g)` when `f` and `g` are at least 1 everywhere.
theorem Cost.mulPositive ∀ [s: Type] (f g t u: s → Nat)
    (fPositive: ∀ (x: s) => 1 ≤ f x)
    (gPositive: ∀ (x: s) => 1 ≤ g x)
    (ht: Cost.O f t)
    (hu: Cost.O g u):
    Cost.O (x => f x * g x) (x => t x * u x) :=
  Cost.trans
    (x => f x * g x)
    (x => (f x + 1) * (g x + 1))
    (x => t x * u x)
    (Cost.mul f g t u ht hu)
    (Cost.ofLe (x => f x * g x) (x => (f x + 1) * (g x + 1)) 4 0 (x =>
      let first := Nat.leMulRight (f x + 1) (2 * f x) (g x + 1) (arithmetic [fPositive x])
      let second := Cost.mulLe (2 * f x) (g x + 1) (2 * g x) (arithmetic [gPositive x])
      let spread: 2 * f x * (2 * g x) = 4 * (f x * g x) := algebra
      arithmetic [first, second, spread]))

--| The loop rule for `O`, steps of one cost: `u` steps, each in `O(g)`,
--| are together in `O(u * (g + 1))`. The `+ 1` is needed: each step may
--| cost 1 where `g` is 0.
theorem Cost.times ∀ [s: Type] (g t u: s → Nat) (h: Cost.O g t): Cost.O (x => u x * (g x + 1)) (x => u x * t x) :=
  Cost.ofDominates
    (x => u x * (g x + 1))
    (x => u x * t x)
    (Cost.dominatesTimes (x => g x + 1) t u ((Cost.iffDominates g t).forward h))

--| The loop rule for `O`, a step per item: when each step's cost is in
--| `O(g)` of its item, the loop's cost is in `O` of the sum of `g` over
--| the items plus the number of items.
theorem Cost.sumBy ∀ [r s: Type] (g t: s → Nat) (items: r → List s)
    (h: Cost.O g t):
    Cost.O (y => (items y).sumBy g + (items y).length) (y => (items y).sumBy t) :=
  Exists.elim h (c rest =>
    Exists.elim rest (d bound =>
      Cost.ofLe (y => (items y).sumBy g + (items y).length) (y => (items y).sumBy t) (c + d) 0 (y =>
        let spread: (c + d) * ((items y).sumBy g + (items y).length)
          = c * (items y).sumBy g + d * (items y).length + (c * (items y).length + d * (items y).sumBy g) :=
          algebra
        arithmetic [Cost.sumByLe g t c d bound (items y), spread])))

--| To the textbook form: when `g` is at least 1 on every input of size
--| `threshold` or more, `t ∈ O(g)` gives a constant `m` with `t x ≤ m * g
--| x` on all those inputs. `size` is any measure of the input.
theorem Cost.threshold ∀ [s: Type] (g t size: s → Nat) (threshold: Nat)
    (h: Cost.O g t)
    (positive: ∀ (x: s) => threshold ≤ size x → 1 ≤ g x):
    ∃ (m: Nat) => ∀ (x: s) => threshold ≤ size x → t x ≤ m * g x :=
  Exists.elim h (c rest =>
    Exists.elim rest (d bound =>
      Witness (c + d) (x large =>
        let spread: (c + d) * g x = c * g x + d * g x := algebra
        let atLeast := Nat.leMulPos d (g x) (arithmetic [positive x large])
        arithmetic [bound x, spread, atLeast])))

--| A bound from `start` on, with a constant term, gives an `O`: each
--| number below `start` adds its own cost to the constant term.
theorem Cost.ofThresholdFrom ∀ (g t: Nat → Nat) (m start d: Nat)
    (h: ∀ (n: Nat) => start ≤ n → t n ≤ m * g n + d):
    Cost.O g t :=
  match start with
    | Zero => Cost.ofLe g t m d (n => h n arithmetic)
    | Succ k => Cost.ofThresholdFrom g t m k (d + t k) (n from =>
      if large: k + 1 ≤ n then arithmetic [h n (arithmetic [large])]
      else
        let same: n = k := arithmetic [from, large]
        rewrite same then arithmetic)

--| From the textbook form, for functions of one number: a constant `m`
--| with `t n ≤ m * g n` for every `n` from `threshold` on gives `t ∈
--| O(g)`. The finitely many smaller `n` go into the constant term.
theorem Cost.ofThreshold ∀ (g t: Nat → Nat) (m threshold: Nat)
    (h: ∀ (n: Nat) => threshold ≤ n → t n ≤ m * g n):
    Cost.O g t :=
  Cost.ofThresholdFrom g t m threshold 0 (n large => arithmetic [h n large])
