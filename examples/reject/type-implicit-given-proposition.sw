-- expect-error: E-UNIVERSE
-- A generic function over `[a: Type]` takes no proof: `h` would make `a`
-- the proposition `1 = 1`, which is in `Prop`, not `Type`. The error is at
-- the call, naming the parameter and the proposition.

def myId [a: Type] (x: a): a := x

theorem same ∀ (h: 1 = 1): 1 = 1 := myId h
