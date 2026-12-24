-- Local helpers with no written type, in definitions that say `Partial`
-- themselves: a helper is partial when it runs something that is, and total
-- otherwise (SW-7886).
import Std (IO, List, Nat, Option)

ability Log where
  log: Text → {Log} ()

-- The lines `prog` logs, in order.
def Log.lines (prog: () → {Log | e} ()): {e} List Text :=
  handle prog() with
    | return _ => []
    | Log.log line, resume =>
      let later := resume ()
      [line, ..later]

-- Counts up until `limit`: nothing shows that it stops.
def climb (limit n: Nat): {Partial} Nat := if n ≥ limit then n else climb limit (n + 1)

-- The helper calls a callback in the definition's own partial row.
def through (say: Nat → {Partial | e} Nat) (n: Nat): {Partial | e} Nat :=
  let helper := (k: Nat) => say (k + 1)
  climb 3 (helper n)

-- It calls a partial function, and another helper that does.
def nested (n: Nat): {Partial} Nat :=
  let inner := k => climb 5 k
  let outer := (k: Nat) =>
    match k with
      | 0 => inner 0
      | Succ below => inner below + 1
  outer n + outer 0

-- It performs an ability first, then runs something partial.
def both (n: Nat): {Log, Partial} Nat :=
  let helper := (k: Nat) =>
    Log.log "from ${k}"
    climb 4 k
  helper n

-- Something partial, then a callback in `e`: the signature's `e` may be
-- partial, and the helper is partial whether it is or not.
def after (say: Nat → {Partial | e} ()) (n: Nat): {Partial | e} Nat :=
  let helper := (k: Nat) =>
    let top := climb 4 k
    say top
    top
  helper n

-- A helper that calls the definition it is in.
def halvings (n: Nat): {Partial} Nat :=
  let next := (k: Nat) => halvings (k / 2)
  if n ≤ 1 then 0 else next n + 1

-- One that runs nothing partial is total, so it can go where only total code
-- can: `List.sortBy` takes a comparison that finishes.
def ranked (xs: List Nat): {Partial} List Nat :=
  let key := (k: Nat) => 10 - k
  let sorted := xs.sortBy (x y => Ord.compare (key x) (key y))
  sorted.map (climb 2)

-- Called where a `match` has replaced a variable that was in scope.
def viaMatch (xs: List Nat): {Partial} Nat :=
  let helper := (k: Nat) => climb 5 k
  match xs with
    | [] => 0
    | [x, .._] => helper x

-- The same in a callback, where the definition's own row has an `e`.
def viaCallback (say: Nat → {Partial | e} Nat) (n: Nat): {Partial | e} Nat := match n with
  | 0 => 0
  | Succ m =>
    let helper := (k: Nat) => climb 5 k
    match m with
      | 0 => helper 1
      | Succ j => say (helper j)

-- Two parameters, each way of writing them.
def two (n: Nat): {Partial} Nat :=
  let apart := (j k: Nat) => climb 5 (j + k)
  let together := (j k: Nat) => climb 5 (j * k)
  apart 1 n + together 2 n

-- A helper that returns a function, both partial.
def returning (n: Nat): {Partial} Nat :=
  let helper := (j: Nat) =>
    let top := climb 5 j
    (k: Nat) => climb 9 (top + k)
  let rest := helper 1
  rest n

-- A partial function with no written type, stored and taken out.
type Box: Type = | MkBox (run: Nat → {Partial} Nat)

def boxed (n: Nat): {Partial} Nat := match MkBox ((k: Nat) => climb 5 k) with | MkBox run => run n

-- Stored from the arms of a `match`, in a definition with a row variable.
def boxFor (say: Nat → {e} Nat) (n: Nat): {e} Box :=
  let helper := (k: Nat) => climb 6 k
  match n with
    | 0 => MkBox helper
    | Succ m =>
      let _ := say m
      MkBox helper

-- A total definition can hold a partial helper, as it can one whose type is
-- written, as long as it doesn't call it.
def later (n: Nat): () → {Partial} Nat :=
  let helper := (k: Nat) => climb 7 k
  () => helper n

test "a callback" := through (n => n + 1) 0 == 3
test "a partial callback" := through (n => climb 9 n) 0 == 9
test "a helper calling a helper" := nested 8 == 13
test "an ability and a partial function" :=
  Log.lines (() =>
    let top := both 2
    Log.log "to ${top}")
    == ["from 2", "to 4"]
test "a partial function and a callback" :=
  Log.lines (() =>
    let top := after (n => Log.log "say ${n}") 1
    Log.log "to ${top}")
    == ["say 4", "to 4"]
test "a recursive helper" := halvings 9 == 3
test "a total helper" := ranked [1, 5, 0] == [5, 2, 2]
test "a helper called in an arm" := viaMatch [1, 2] == 5
test "a helper called in an arm, beside a callback" := viaCallback (n => climb 8 n) 3 == 8
test "a helper with two parameters" := two 7 == 22
test "a helper returning a function" := returning 2 == 9
test "a partial function in a box" := boxed 2 == 5
test "a box made in an arm" := match boxFor (n => n) 4 with | MkBox run => run 0 == 6
test "a test's own helper" :=
  let helper := (k: Nat) => climb 9 k
  match 3 with
    | 0 => False
    | n => helper n == 9
test "a helper kept for later" := later 2 () == 7

def main(): {IO, Partial} () := IO.print "${nested 8} ${halvings 9}"
