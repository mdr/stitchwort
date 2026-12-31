-- A parameter hides a definition of its name in the `decreasing` measure too,
-- as it does in the body: `steps` doesn't use `span`, which calls it, so the
-- two aren't checked together.
type Span = { low: Nat, high: Nat }

def steps (span: Span): Nat
    decreasing span.high - span.low
:=
  if span.low < span.high then steps { low = span.low + 1, high = span.high } + 1 else 0

def span (high: Nat): Nat := steps { low = 0, high }

def rootFrom (bound done: Nat): Nat
    decreasing bound - done
:=
  if done < bound then rootFrom bound (done + 1) else done

theorem done ∀ (n: Nat): rootFrom n n = rootFrom n n := byComputing

test "span" := span 3 == 3
