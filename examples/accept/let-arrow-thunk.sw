-- `let p <- e` on a thunk, a record around a function, once it has a
-- `Monad` instance (docs/proposals/lawful-monad.md's probe `P34`, which
-- `<-` refused before SW-6436). Two thunks are equal when forcing them
-- gives the same value, which `Thunk.ext` proves with function
-- extensionality; each law is then a computation.

import Std (Functor, Monad, Eq, Quot)

type Thunk (a: Type) = { force: () → a }

def Thunk.pure (x: a): Thunk a := { force = () => x }

def Thunk.flatMap (m: Thunk a) (k: a → Thunk b): Thunk b := { force = () => (k (m.force ())).force () }

theorem Thunk.ext ∀ [a: Type] (p q: Thunk a) (same: p.force () = q.force ()): p = q :=
  Eq.cong (force => ({ force = force }: Thunk a)) (Quot.funext _ (u => a) p.force q.force (match | () => same))

instance Thunk.instFunctor: Functor Thunk := {
  map = m g => Thunk.flatMap m (x => Thunk.pure (g x)),
  mapId = x => Thunk.ext _ x byComputing,
  mapMap = x g h => Thunk.ext _ _ byComputing
}

instance Thunk.instMonad: Monad Thunk := {
  pure = Thunk.pure,
  flatMap = Thunk.flatMap,
  pureFlatMap = x k => Thunk.ext _ _ byComputing,
  flatMapPure = m => Thunk.ext _ m byComputing,
  flatMapAssoc = m k h => Thunk.ext _ _ byComputing,
  mapIsFlatMap = m g => byComputing
}

def lookup (n: Nat): Thunk Nat := { force = () => n }

def both (x y: Nat): Thunk Nat :=
  let a <- lookup x
  let b <- lookup y
  { force = () => a + b }

test "both" := (both 2 3).force () == 5

-- The goal shows `Thunk.flatMap`, the instance's own function.
theorem bothIsFlatMap ∀ (x y: Nat):
    both x y = Thunk.flatMap (lookup x) (a => Thunk.flatMap (lookup y) (b => { force = () => a + b })) :=
  byComputing
