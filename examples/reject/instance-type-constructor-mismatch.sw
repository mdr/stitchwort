-- expect-error: E-INSTANCE-NONE
-- An instance over a type constructor is found by the type's name, then
-- its lambda must be the one needed (docs/proposals/lawful-monad.md §4.5).
-- `Functor (a => Two a b)` maps the first field for any second; it isn't
-- an instance for `a => Two a a`, which has no fixed second type.

type Two (a: Type) (b: Type) = { first: a, second: b }

interface Functor (f: Type → Type) = { map: [a b: Type] → f a → (a → b) → f b }

instance twoFunctor: Functor (a => Two a b) := { map = t g => { first = g t.first, second = t.second } }

def mapBoth [auto functor: Functor (a => Two a a)] (t: Two Nat Nat): Two Nat Nat :=
  Functor.map [f := a => Two a a] t (n => n + 1)

def bothBumped: Two Nat Nat := mapBoth { first = 1, second = 2 }
