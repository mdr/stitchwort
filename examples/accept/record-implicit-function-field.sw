-- A record with a function field that starts with an implicit parameter: the
-- type is made, without a `T.ext`, whose `x.f = y.f` couldn't be written
-- (SW-9183). `examples/reject/record-ext-implicit-field.sw` has what is said.
type Joiner (f: Type → Type): Type 1 = { flatten: ∀ [a: Type] => f (f a) → f a }

type Keeper: Type 1 = { keep: ∀ [a: Type] => a → a, count: Nat }

-- Nor is such a field read back by an update lemma; the others are.
type Holder: Type 1 = | MkHolder (hold: ∀ [a: Type] => a → a) (size: Nat)

theorem sizeKept ∀ (h: Holder) (size: Nat): ({ h | size = size }).size = size := Holder.size.update.size h size

def twice (k: Keeper): Nat := k.keep (k.keep k.count)

test "a field with an implicit parameter is used" := twice { keep = x => x, count = 3 } == 3

def Holder.doubled (h: Holder): Holder := { h | hold = x => h.hold (h.hold x) }

test "such a field is updated" := (MkHolder (hold := x => x) (size := 2)).doubled.size == 2
