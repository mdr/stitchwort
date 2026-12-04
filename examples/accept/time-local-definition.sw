-- A local definition has a time function, named from outside as the
-- definition is: `weighted.go.time`. It takes what `weighted.go` does, the
-- outer variables `go` uses (`weight`) and then its own parameters, so its
-- cost is proved by the same induction as a top-level definition's, and the
-- owner's time is stated with it.
import Std (Cost, Nat)
import Std.Cost (O)

def weighted (weight: Nat) (xs: List Nat): Nat :=
  def go (total: Nat): (rest: List Nat) → Nat
    | [] => total
    | [x, ..rest] => go (total + x * weight) rest
  go 0 xs

test "go's time" := weighted.go.time 2 0 [1, 2] == 7

-- Each element costs its `+` and `*` and one call of `go`.
theorem goTime ∀ (weight total: Nat) (rest: List Nat): weighted.go.time weight total rest = 3 * rest.length + 1 :=
  match rest with
    | [] => byComputing
    | [x, ..rest] => arithmetic [goTime weight (total + x * weight) rest]

-- The owner's time is one call of its own plus `go`'s.
theorem weightedTime ∀ (weight: Nat) (xs: List Nat): weighted.time weight xs = 3 * xs.length + 2 :=
  arithmetic [goTime weight 0 xs]

theorem weightedLinear: weighted.time ∈ O (n) where n := xs.length :=
  Cost.ofLe _ _ 3 2 (args => arithmetic [weightedTime args.fst args.snd])

-- One inside another: `b` uses only `k` of what is around it.
def nested (k n: Nat): Nat :=
  def a (m: Nat): Nat :=
    def b: Nat → Nat
      | 0 => k
      | Succ j => b j + 1
    b m
  a n

theorem nestedBTime ∀ (k j: Nat): nested.a.b.time k j = 2 * j + 1 := match j with
  | 0 => byComputing
  | Succ i => arithmetic [nestedBTime k i]
