--| What to do with functions: compose them ([`Function.compose`], which
--| `g ∘ f`, `g << f` and `f >> g` write, and its laws) and give a function of
--| two arguments a pair ([`Function.uncurry`]). A dot call on a function looks
--| here, so `g.compose f` and `distanceTo.uncurry` work.
-- Loaded with the core: The operators lower to `Function.compose`, which
-- must be there without an import, and its row needs the effect machinery
-- (docs/proposals/composition.md §3.1).

--| `g` after `f`: `(g ∘ f) x` is `g (f x)`. Written `g ∘ f` or `g << f`,
--| or forwards, in the order the functions run, `f >> g`; all three are this
--| function, and goals show `g ∘ f`. `xs.map (show ∘ score)` shows each
--| score. Either function may perform abilities, which the composite then
--| performs: with `parse: Text → {Fail} Nat`, `double ∘ parse` is a
--| `Text → {Fail} Nat`.
@[allow "compose"] -- the definition of `∘` itself
def Function.compose (g: b → {e} c) (f: a → {e} b): a → {e} c := x => g (f x)

--| Applying a composite applies the second function, then the first.
theorem Function.composeApply ∀ (g: b → c) (f: a → b) (x: a): (g ∘ f) x = g (f x) := byComputing

--| Composition is associative: how a chain is grouped doesn't matter.
theorem Function.composeAssoc ∀ (h: c → d) (g: b → c) (f: a → b): (h ∘ g) ∘ f = h ∘ (g ∘ f) := byComputing

--| `id` before anything changes nothing.
theorem Function.idCompose ∀ (f: a → b): id ∘ f = f := byComputing

--| `id` after anything changes nothing.
theorem Function.composeId ∀ (f: a → b): f ∘ id = f := byComputing

--| `f` applied to the two parts of a pair: `(+).uncurry (2, 3)` is `5`. It
--| lets a two-argument function take the pairs a list holds, as in
--| `pairs.map Connection.between.uncurry`; where the parts deserve names in
--| the body, a lambda `(((first, second)) => …)` reads better.
def Function.uncurry (f: a → b → c) (pair: (a, b)): c := f pair.fst pair.snd

test "compose" := (Bool.not ∘ Bool.not) True == True ∧ ((n => n + 1) >> (n => n * 2)) 3 == 8

test "uncurry" := (+).uncurry (2, 3) == 5 ∧ (a b => a).uncurry (7, True) == 7
