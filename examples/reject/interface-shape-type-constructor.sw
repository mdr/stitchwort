-- expect-error: E-INTERFACE-SHAPE
-- An interface over a type constructor has that one parameter
-- (docs/proposals/lawful-monad.md §4.5): instances are found by the type
-- name it's about, and nothing yet fixes a second one.

interface Traverse (f: Type → Type) (g: Type → Type) = {
  traverse: [a b: Type] → f a → (a → g b) → g (f b)
}
