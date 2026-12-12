-- An `if` with no `else`, as a line of a block with lines after it
-- (docs/proposals/early-exit.md): a step, which does its branch and carries
-- on, or, when the branch can't return (it fits `Empty`), a check, whose
-- lines below know the condition is false.
import Std (Abort, Bool, Emit, Fail, IO, List, Nat, State, Text)

-- A check: the lines below know `rounds ≠ 0`, so `rounds - 1 < rounds`.
def countdown (rounds acc: Nat): {Fail} Nat
    decreasing rounds
:=
  if rounds == 0 then Fail.fail "ran out"
  let next := acc + 1
  if next > 10 then next else countdown (rounds - 1) next

test "a check leaves the block, and the lines below run otherwise" :=
  Fail.toOption (() => countdown 3 0) == None && Fail.toOption (() => countdown 20 0) == Some 11

-- Each kind of branch that can't return is a check: `Fail.fail`,
-- `Abort.abort`, `Fail.stop` (whose type is only `Empty`), a user's helper
-- of any type, a block ending in one, and an `if` whose branches all are.
def giveUp (msg: Text): {Fail} a := Fail.fail "gave up: ${msg}"

def firstOf (xs: List Nat): {Fail} Nat :=
  if xs.isEmpty then Fail.fail "no items"
  if xs.length > 100 then Fail.stop "too many"
  if xs.length > 50 then giveUp "many"
  if xs.length > 40 then
    let n := xs.length
    Fail.fail "over forty: ${n}"
  if xs.length > 30 then (if xs.length > 35 then Fail.fail "a" else Fail.fail "b")
  xs.length

def orAbort (xs: List Nat): {Abort} Nat :=
  if h: xs.isEmpty then Abort.abort()
  xs.length

test "checks stop where their condition holds" :=
  Fail.toOption (() => firstOf []) == None
    && Fail.toOption (() => firstOf [7, 8]) == Some 2
    && Abort.toOption (() => orAbort []) == None

-- The facts of a check: a decided proposition gives `¬P` below, so the
-- bound `getLt` needs is found.
def at (xs: List Nat) (i: Nat): {Fail} Nat :=
  if i >= xs.length then Fail.fail "off the end"
  xs.getLt i

test "a bounds check flat" := Fail.toOption (() => at [1, 2] 1) == Some 2

-- Named, the fact below is `h: ¬…`, by name.
def nonEmptyLength (xs: List Nat): {Fail} Nat :=
  if h: xs = [] then Fail.fail "empty"
  let proof: ¬(xs = []) := h
  xs.length

-- A step: the branch is a `()`, and the lines below run either way.
def shout (loud: Bool): {IO} () :=
  if loud then IO.print "HI"
  IO.print "done"

def bump (changed: Bool) (next: Nat): {State Nat} Nat :=
  if changed then State.put next
  State.get ()

def evens (xs: List Nat): {Emit Nat} () := match xs with
  | [] => ()
  | [x, ..rest] =>
    if x % 2 == 0 then Emit.emit x
    evens rest

test "a step's lines below run either way" :=
  State.run 1 (() => bump True 5) == (5, 5)
    && State.run 1 (() => bump False 5) == (1, 1)
    && Emit.items (() => evens [1, 2, 3, 4]) == [2, 4]

-- `Fail.ensure` returns `()`: as a line it is a step, with no fact below.
def ensured (n: Nat): {Fail} Nat :=
  if n > 3 then Fail.ensure (n < 10) "too big"
  n

-- In a proof there is nothing to carry on from: the line is the case split,
-- and the lines below have `h: ¬(n = 0)`.
theorem zeroOrPositive ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then Inl h
  Inr arithmetic
