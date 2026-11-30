namespace Probe.P03

interface Functor (f: Type → Type): Type 1 = {
  map: (a: Type) → (b: Type) → (a → b) → f a → f b
}
