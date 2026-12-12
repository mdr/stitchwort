-- A local definition that uses a `let` of its owner's body reads, when it
-- runs, the value the owner computed, as a closure would: `table` is built
-- once per call of `counted`, not once per call of `lookup` (SW-6607). For
-- proofs `lookup` still re-creates the `let`, so they know its value.
-- `machine_profile_counts_a_let_once` in `crates/cli/tests/running/run.rs`
-- counts the calls of `List.map`.

import Std (List, Nat, Option)

def counted (n: Nat): Nat :=
  let table := (0 ..< n).map (i => i * i)
  def lookup (i: Nat): Nat := table.getOr i 0
  (0 ..< n).foldLeft 0 (total i => total + lookup i)

test "counted 4" := counted 4 == 14

-- A recursive one passes the value on to itself.
def summed (n: Nat): Nat :=
  let table := (0 ..< n).map (i => i + 1)
  def go: Nat -> Nat
    | 0 => 0
    | Succ k => table.getOr k 0 + go k
  go n

test "summed 4" := summed 4 == 10

-- One that calls another passes it on too.
def doubled (n: Nat): Nat :=
  let table := (0 ..< n).map (i => i * 2)
  def lookup (i: Nat): Nat := table.getOr i 0
  def both (i: Nat): Nat := lookup i + table.getOr i 0
  (0 ..< n).foldLeft 0 (total i => total + both i)

test "doubled 4" := doubled 4 == 24

-- A `match` that calls one passes the value on too.
def picked (n: Nat): Nat :=
  let table := (0 ..< n).map (i => i * 3)
  def lookup (i: Nat): Nat := table.getOr i 0
  (0 ..< n).foldLeft 0 (total i =>
    total
      + match i % 2 with
        | 0 => lookup i
        | _ => 1)

test "picked 4" := picked 4 == 8

-- A `@[tailrec]` one still runs as a loop.
def walked (n: Nat): Nat :=
  let step := (0 ..< 3).map (i => i + n % 2) |> .sum
  @[tailrec]
  def go: Nat → Nat → Nat
    | 0, acc => acc
    | Succ k, acc => go k (acc + step)
  go n 0

test "walked 3" := walked 3 == 18

-- One in a `match`'s alternative, using a `let` from before the `match`
-- that the alternative uses too, reads the value the `match` is given.
def armed (n: Nat): Nat :=
  let table := (0 ..< n).map (i => i * 4)
  match n % 2 with
    | 0 =>
      def lookup (i: Nat): Nat := table.getOr i 0
      (0 ..< n).foldLeft (table.getOr 1 0) (total i => total + lookup i)
    | _ => 0

test "armed 4" := armed 4 == 28

-- Mutually recursive ones pass it to each other, even the one that
-- doesn't use it itself.
def parity (n: Nat): Nat :=
  let table := (0 ..< n).map (i => i + 1)
  def isEven: Nat -> Nat
    | 0 => 0
    | Succ k => isOdd k
  def isOdd: Nat -> Nat
    | 0 => 1
    | Succ k => table.getOr k 0 + isEven k
  isEven n

test "parity 4" := parity 4 == 4

theorem countedTwo: counted 2 = 1 := byComputing

def main(): {IO} () := IO.print "${counted 200} ${summed 200} ${doubled 200} ${picked 200} ${armed 200} ${parity 200}"
