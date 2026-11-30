namespace Probe.P01

interface Functor (f: Type → Type) = { map: [a b: Type] → (a → b) → f a → f b }
