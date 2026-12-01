--| Composing functions: [`Function.compose`], which `g ∘ f`, `g << f` and
--| `f >> g` write, and its laws.
-- Loaded with the core: The operators lower to `Function.compose`, which
-- must be there without an import, and its row needs the effect machinery
-- (docs/proposals/composition.md §3.1).

--| `g` after `f`: `(g ∘ f) x` is `g (f x)`. Written `g ∘ f` or `g << f`,
--| or forwards, in the order the functions run, `f >> g`; all three are this
--| function, and goals show `g ∘ f`. `xs.map (show ∘ score)` shows each
--| score. Either function may perform abilities, which the composite then
--| performs: with `parse: Text → {Fail} Nat`, `double ∘ parse` is a
--| `Text → {Fail} Nat`.
def Function.compose (g: b → {e} c) (f: a → {e} b): a → {e} c := x => g (f x)

--| Applying a composite applies the second function, then the first.
theorem Function.composeApply ∀ (g: b → c) (f: a → b) (x: a): (g ∘ f) x = g (f x) := byComputing

--| Composition is associative: how a chain is grouped doesn't matter.
theorem Function.composeAssoc ∀ (h: c → d) (g: b → c) (f: a → b): (h ∘ g) ∘ f = h ∘ (g ∘ f) := byComputing

--| `id` before anything changes nothing.
theorem Function.idCompose ∀ (f: a → b): id ∘ f = f := byComputing

--| `id` after anything changes nothing.
theorem Function.composeId ∀ (f: a → b): f ∘ id = f := byComputing

test "compose" := (Bool.not ∘ Bool.not) True == True ∧ ((n => n + 1) >> (n => n * 2)) 3 == 8
