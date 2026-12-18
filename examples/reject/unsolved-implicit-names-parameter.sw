-- expect-error: E-UNSOLVED

-- `keep`'s `a` is fixed by nothing: the note names the call's parameter, not
-- a bare "supply it explicitly" with a made-up `f`.
def keep (_decl: a) (n: Nat): Nat := n

def go: Nat := keep _ 4
