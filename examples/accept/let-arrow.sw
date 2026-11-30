-- `let p <- e` in a block (D3823, docs/proposals/direct-style-option.md):
-- the rest of the block is a function of what the `Option` or `Result` `e`
-- holds, so the block stops with `None` (or the `Err`) at the first step
-- that has nothing. It is `e.flatMap (p => rest)`, or `e.map (p => r)` when
-- the rest is `Some r` or `Ok r`: the same terms as the calls written by
-- hand, which the theorems at the end show.

import Std (Option)

type Gate = { left: Text, right: Text }

def find (wires: List (Text, Nat)) (name: Text): Option Nat := wires.find (((wire, _)) => wire == name) |> .map .snd

-- Two steps and a result made from both.
def Gate.fire (gate: Gate) (wires: List (Text, Nat)): Option Nat :=
  let left <- find wires gate.left
  let right <- find wires gate.right
  Some (left + right)

-- The hand-written nest that `fire` stands for.
def Gate.fireByHand (gate: Gate) (wires: List (Text, Nat)): Option Nat :=
  find wires gate.left |> .flatMap (left => find wires gate.right |> .map (right => left + right))

-- `←` is the same arrow. A tuple pattern takes the value apart, and the
-- last line may be any `Option`, here a recursive call.
def sumPairs (pairs: List (Option (Nat, Nat))): Option Nat := match pairs with
  | [] => Some 0
  | [pair, ..rest] =>
    let (a, b) ← pair
    let total <- sumPairs rest
    Some (a + b + total)

-- A `Result` passes its error on. Lines in between are ordinary.
def parseDigit (c: Char): Result Nat Text := c.digitValue.toResult "not a digit: ${c}"

def twoDigits (text: Text): Result Nat Text := match text.toList with
  | [a, b] =>
    let tens <- parseDigit a
    let scaled := tens * 10
    let ones <- parseDigit b
    Ok (scaled + ones)
  | _ => Err "not two characters"

-- In a lambda's block, `<-` binds within the lambda: each element gives its
-- own `Option`.
def halves (xs: List Nat): List (Option Nat) := xs.map (x =>
  let small <- if x < 100 then Some x else None
  if small % 2 == 0 then Some (small / 2) else None)

-- Nesting: blocks with arrows in a `match` arm, and as the value after an
-- arrow. Each `<-` skips the rest of its own block.
def firstTwo (xs: List (Option Nat)): Option Nat := match xs with
  | [first, second, .._] =>
    let doubled <-
      let a <- first
      Some (a * 2)
    let b <- second
    Some (doubled + b)
  | _ => None

test "fire" := Gate.fire { left = "x", right = "y" } [("x", 2), ("y", 3)] == Some 5
test "fire, a missing wire" := Gate.fire { left = "x", right = "z" } [("x", 2), ("y", 3)] == None
test "sumPairs" := sumPairs [Some (1, 2), Some (3, 4)] == Some 10
test "sumPairs, a gap" := sumPairs [Some (1, 2), None] == None
test "twoDigits" := twoDigits "42" == Ok 42
test "twoDigits, the error passes on" := twoDigits "4x" == Err "not a digit: x"
test "halves" := halves [4, 5, 200] == [Some 2, None, None]
test "firstTwo" := firstTwo [Some 1, Some 2] == Some 4
test "firstTwo, a gap" := firstTwo [None, Some 2] == None

-- The arrow is the hand-written term: the two definitions are equal by
-- computation alone.
theorem fireIsByHand ∀ (gate: Gate) (wires: List (Text, Nat)): gate.fire wires = gate.fireByHand wires := byComputing

-- A proof through the arrow reads the `flatMap` and `map` it stands for:
-- if `fire` gives a value, the left wire has one.
theorem fireHasLeft ∀ (gate: Gate) (wires: List (Text, Nat)) (v: Nat)
    (h: gate.fire wires = Some v):
    find wires gate.left ≠ None :=
  Option.flatMapEqSome
    (find wires gate.left)
    (left => find wires gate.right |> .map (right => left + right))
    v
    h
    (u found rest => rewrite found then (e => Option.noneNotSome u e.flipped))
