-- A variable that a signature binds takes its type arguments along: with
-- `f: Type → Type`, the `a` of `f a` is a type, so it's bound automatically
-- as in `List a` (SW-5390).
def same (f: Type → Type) (x: f a): f a := x

def convert [f g: Type → Type] (each: ∀ [b: Type] => f b → g b) (x: f a): g a := each x

test "named by hand, as before" := same List [1, 2] == [1, 2]

-- Used as an argument of `List` too, and with two arguments.
def first (f: Type → Type) (x: f a) (_others: List a): f a := x

def swap (pair: Type → Type → Type) (turn: pair a b → pair b a) (x: pair a b): pair b a := turn x

-- Of a kind that takes a type and a value, only the type: `n` is named.
def keep (sized: Type → Nat → Type) [n: Nat] (x: sized a n): sized a n := x

-- A predicate on types.
theorem holds ∀ (p: Type → Prop) (h: p a): p a := h

-- In the kind, brackets and a name change nothing.
def named (f: (item: Type) → Type) (x: f a): f a := x
