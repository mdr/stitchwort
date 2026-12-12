-- `let p := e else x` binds the pattern's names for the lines below when
-- `e` matches `p`, and is `x` otherwise: it is `match e with | p => <the
-- lines below> | _ => x` (docs/proposals/early-exit.md §6). `x` may be a
-- value, as an `else` branch is, or a computation that fails.
import Std (Exists, Fail, List, Map, Nat, Option, Result)

-- An `Option`, failing when it's `None`.
def priceOf (prices: Map Text Nat) (item: Text): {Fail} Nat :=
  let Some price := prices.get item else Fail.fail "no price for ${item}"
  price * 2

-- A list pattern, with a default value.
def firstPlusOne (xs: List Nat): Nat :=
  let [x, .._] := xs else 0
  x + 1

-- `Succ` on a `Nat`.
def predOrZero (n: Nat): Nat :=
  let Succ m := n else 0
  m

-- `Result`: the error case gives the default.
def okOr (r: Result Nat Text) (default: Nat): Nat :=
  let Ok v := r else default
  v + 1

-- The value runs once, before either branch.
def counted (xs: List Nat): {Fail} Nat :=
  let [_, second, .._] := xs.map (x => x * 10) else Fail.fail "fewer than two"
  second

-- A value with an `if` in brackets.
def chosen (useFirst: Bool) (a b: Option Nat): Nat :=
  let Some v := (if useFirst then a else b) else 0
  v

-- In a proof, the `match` refines the goal: below the line `o` is `Some x`,
-- and in the `else`, as in a `match`'s `_` arm, `o = None` computes.
theorem someOrNone ∀ (o: Option Nat): o = None ∨ (∃ (x: Nat) => o = Some x) :=
  let Some x := o else Inl byComputing
  Inr (Witness x byComputing)

test "an Option" := Fail.toOption (() => priceOf (Map.fromList [("tea", 3)]) "tea") == Some 6
test "a missing key fails" := Fail.toOption (() => priceOf (Map.fromList [("tea", 3)]) "cake") == None
test "a list" := firstPlusOne [4, 5] == 5 && firstPlusOne [] == 0
test "Succ" := predOrZero 5 == 4 && predOrZero 0 == 0
test "Result" := okOr (Ok 2) 9 == 3 && okOr (Err "bad") 9 == 9
test "the value once" := Fail.toOption (() => counted [1, 2, 3]) == Some 20
test "too short" := Fail.toOption (() => counted [1]) == None
test "a bracketed if" := chosen True (Some 1) (Some 2) == 1 && chosen False (Some 1) None == 0
