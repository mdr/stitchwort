--| Facts about functions in general, whatever they act on: what it means for
--| a function to be its own inverse, and what follows.
-- A file of its own, as for `Bool` and `Iff`, so that programs that never
-- state these don't check them.

--| An involution (a function that undoes itself, `f (f x) = x`) is
--| injective: equal results come from equal arguments. `List.reverse` and
--| `not` are involutions.
theorem Function.involutionInjective ∀ (f: a → a) (h: ∀ (x: a) => f (f x) = x) (x y: a) (e: f x = f y): x = y := calc x
  _ = f (f x) := (h x).flipped
  _ = f (f y) := Eq.cong f e
  _ = y := h y

--| Functions that give equal results for every argument are equal. `f` and
--| `g` come from the goal, so `theorem: half ∘ twice = id := Function.ext
--| halfTwice` needs no `_ _ _ _` and the pointwise proof is all it takes.
--| This is `Quot.funext` for functions whose result type doesn't depend on
--| the argument; the dependent form stays `Quot.funext`.
theorem Function.ext ∀ [f g: a → b] (h: ∀ (x: a) => f x = g x): f = g := Quot.funext _ _ _ _ h

--| A thunk that only runs `run` is `run`. The two aren't equal by computing,
--| since a `()` that isn't known doesn't compute to `()`, so a fact about the
--| one is carried to the other by a rewrite: with `h: holds run`,
--| `rewrite Function.thunkEta run then h` proves `holds (() => run ())`, and
--| `rewrite <- Function.thunkEta run then …` goes the other way. `run` may
--| perform any abilities, or none.
@[thunk.eta]
theorem Function.thunkEta ∀ (run: () → {e} a): (() => run ()) = run := Function.ext (match | () => byComputing)

--| A left inverse, as an equation of functions: if `g (f x) = x` for every
--| `x`, then `g ∘ f` is `id`. `factor ∘ distribute = id` is
--| `Function.leftInverse factorDistribute`.
theorem Function.leftInverse ∀ [g: b → a] [f: a → b] (h: ∀ (x: a) => g (f x) = x): g ∘ f = id := Function.ext h
