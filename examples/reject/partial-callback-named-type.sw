-- expect-error: E-PARTIAL-CALLBACK
-- As partial-callback.sw, with the callback's type behind a name: what is
-- said of its row is read from what the name stands for.
type Step = Nat → {Partial} Nat

def useP (k: Step) (n: Nat): {Partial} Nat := k n

def loop (n: Nat): {Partial} Nat := useP loop n
