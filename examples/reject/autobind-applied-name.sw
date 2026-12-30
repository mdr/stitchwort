-- expect-error: E-UNKNOWN-NAME
-- `a` and `b` are bound automatically, but not `f`, which is applied: the
-- error says how to name it. The others are bound beside it then, as in
-- `named`.
def named [f: Type → Type] (_xs: f a) (_each: a → b) (ys: f b): f b := ys

def unnamed (_xs: f a) (_each: a → b) (ys: f b): f b := ys
