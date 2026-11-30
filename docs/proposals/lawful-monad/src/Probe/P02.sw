namespace Probe.P02

type Functor (f: Type → Type): Type 1 = {
  map: (a: Type) → (b: Type) → (a → b) → f a → f b
}
