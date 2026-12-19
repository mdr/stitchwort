namespace CopyModel

-- Probe programs for `copy_model.rs`, which compares what the cost model
-- charges for each array change (consume.rs: one step in place, `size + 1`
-- when it copies) with the copies the machine counts when the same function
-- runs (`run --machine --profile`). Each case has:
--
--   `test "<case> charged N"`: the derived time of the function, at arrays
--     of `size` elements, holds N whole copies (the time divided by `size`,
--     rounded down: the other steps of every case are far below `size`).
--   `run<Case> n`: the function run at arrays of `n` elements, `True` when
--     it gives the right answer. The harness appends a `main` that calls it
--     with `size` plus the number of program arguments, which the optimiser
--     can't know.
--
-- The inputs come from `mk`, which goes through a recursive `hide`: an
-- inlined constructor would let the optimiser see where the array is built
-- and hide the copies. (`mk ()`, taking Unit, would be hoisted to a shared
-- constant, so every change to it would copy.)
import Std (Array, List, Nat, Option)

def size: Nat := 1000

def hide (a: Array Nat): (fuel: Nat) → Array Nat
  | Zero => a
  | Succ k => hide a k

def mk (n: Nat): Array Nat := hide (Array.replicate (count := n) 0) 3

type Duo = { left: Array Nat, right: Array Nat }

type Boxed = { inner: Duo, tag: Nat }

type Game = { cells: Array Nat, turn: Nat }

def duo (n: Nat): Duo := { left = mk n, right = mk n }

def boxed (n: Nat): Boxed := { inner = duo n, tag = 3 }

def game (n: Nat): Game := { cells = mk n, turn = 3 }

-- A change whose array is not used again.
def pushOnly (a: Array Nat): Nat := (a.push 1).size

test "pushOnly charged 0" := pushOnly.time (mk size) / size == 0

def runPushOnly (n: Nat): Bool := pushOnly (mk n) == n + 1

-- array-copy-two-pushes.sw
def twoPushes (a: Array Nat): Nat := ((a.push 1).push 2).size

test "twoPushes charged 0" := twoPushes.time (mk size) / size == 0

def runTwoPushes (n: Nat): Bool := twoPushes (mk n) == n + 2

-- array-copy-used-later.sw: the old version is read after the change.
def usedLater (a: Array Nat): Nat := (a.push 1).size + a.size

test "usedLater charged 1" := usedLater.time (mk size) / size == 1

def runUsedLater (n: Nat): Bool := usedLater (mk n) == 2 * n + 1

-- array-copy-used-later.sw: the shared array is passed to a changing call.
def bump (a: Array Nat): Array Nat := a.set 0 1

def bumpShared (a: Array Nat): Nat := (bump a).size + a.size

test "bumpShared charged 1" := bumpShared.time (mk size) / size == 1

def runBumpShared (n: Nat): Bool := bumpShared (mk n) == 2 * n

-- array-copy-other-field.sw: the other field is read after the change.
def Game.mark (g: Game) (i: Nat): Game := { g | cells = g.cells.set i g.turn }

def markTurn (g: Game): Nat := (g.mark 1).turn

test "markTurn charged 0" := markTurn.time (game size) / size == 0

def runMarkTurn (n: Nat): Bool := markTurn (game n) == 3

-- array-copy-match-other-field.sw: the other field is read in the match.
def matchOther (d: Duo): Nat := match d with | { left, right } => (left.push 1).size + right.size

test "matchOther charged 0" := matchOther.time (duo size) / size == 0

def runMatchOther (n: Nat): Bool := matchOther (duo n) == 2 * n + 1

-- array-copy-live-record.sw: the record still holds the changed field.
def liveRecord (d: Duo): Nat := match d with | { left, right } => (left.push 1).size + d.left.size + right.size

test "liveRecord charged 1" := liveRecord.time (duo size) / size == 1

def runLiveRecord (n: Nat): Bool := liveRecord (duo n) == 3 * n + 1

-- The other field is read before the change.
def readFirst (d: Duo): Nat :=
  let n := d.right.size
  (d.left.push n).size

test "readFirst charged 0" := readFirst.time (duo size) / size == 0

def runReadFirst (n: Nat): Bool := readFirst (duo n) == n + 1

-- SW-7284 review: the change is in an `if` condition and the other field is
-- read in a branch. Charged in place; the machine copies (SW-7286).
def condFlat (d: Duo): Nat := if (d.left.push 1).size > 3 then d.right.size else 0

test "condFlat charged 0" := condFlat.time (duo size) / size == 0

def runCondFlat (n: Nat): Bool := condFlat (duo n) == n

-- The same, one record deeper and through a `let` alias.
def condNested (b: Boxed): Nat := if (b.inner.left.push 1).size > 3 then b.inner.right.size else 0

test "condNested charged 0" := condNested.time (boxed size) / size == 0

def runCondNested (n: Nat): Bool := condNested (boxed n) == n

def condAlias (b: Boxed): Nat :=
  let r := b.inner
  if (b.inner.left.push 1).size > 3 then r.right.size else 0

test "condAlias charged 0" := condAlias.time (boxed size) / size == 0

def runCondAlias (n: Nat): Bool := condAlias (boxed n) == n

-- array-copy-option-param.sw: a changed array inside an `Option`.
def stepOne (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a => Some (if a.size > 1000000 then a else a.push i)
  | None => None

def stepSize (state: Option (Array Nat)): Nat := match stepOne state 5 with
  | Some a => a.size
  | None => 0

test "stepSize charged 0" := stepSize.time (Some (mk size)) / size == 0

def runStepSize (n: Nat): Bool := stepSize (Some (mk n)) == n + 1

-- array-copy-match-twice.sw: the same option matched twice, both arrays
-- changed.
def bothPushed (o: Option (Array Nat)): Nat := match o with
  | Some a =>
    match o with
      | Some b => (a.push 1).size + (b.push 2).size
      | None => 0
  | None => 0

test "bothPushed charged 1" := bothPushed.time (Some (mk size)) / size == 1

def runBothPushed (n: Nat): Bool := bothPushed (Some (mk n)) == 2 * n + 2

-- Three arguments of one call hold the array and the callee changes it
-- through each: the machine makes two copies, where two holders
-- (`bothPushed`) make one. Charged three: the pair rule (consume.rs
-- `second_of_pair`) needs exactly two, so that this is never charged less.
def pushThree (a: Array Nat) (o p: Option (Array Nat)): Nat := match o with
  | Some b =>
    match p with
      | Some c => (a.push 1).size + (b.push 2).size + (c.push 3).size
      | None => 0
  | None => 0

def threeHeld (a: Array Nat): Nat := pushThree a (Some a) (Some a)

test "threeHeld charged 3" := threeHeld.time (mk size) / size == 3

def runThreeHeld (n: Nat): Bool := threeHeld (mk n) == 3 * n + 3

-- The array is passed twice and the callee changes it through one only:
-- the other reference stays held, one copy.
def pushOne (a: Array Nat) (o: Option (Array Nat)): Nat := match o with
  | Some b => (a.push 1).size + b.size
  | None => 0

def oneChanged (a: Array Nat): Nat := pushOne a (Some a)

test "oneChanged charged 1" := oneChanged.time (mk size) / size == 1

def runOneChanged (n: Nat): Bool := oneChanged (mk n) == 2 * n + 1

-- The array is passed twice and the callee changes it through one in each
-- arm: `a` in the `else` arm, where the other argument is dropped, `o`'s in
-- the `then` arm, where `a` is read after. The `then` path (taken here)
-- copies once; the pair rule must not excuse it (review of SW-7288).
def armSplit (a: Array Nat) (o: Option (Array Nat)) (c: Bool): Nat :=
  if c then
    match o with
      | Some b => (b.push 2).size + a.size
      | None => 0
  else (a.push 1).size

def armPair (a: Array Nat): Nat := armSplit a (Some a) (a.size > 0)

test "armPair charged 1" := armPair.time (mk size) / size == 1

def runArmPair (n: Nat): Bool := armPair (mk n) == n + 1 + n

type Tagged = { arr: Array Nat, tag: Nat }

def armSplitRec (a: Array Nat) (x: Tagged) (c: Bool): Nat := if c then (x.arr.push 2).size + a.size else (a.push 1).size

def armPairRec (a: Array Nat): Nat := armSplitRec a { arr = a, tag = 1 } (a.size > 0)

test "armPairRec charged 1" := armPairRec.time (mk size) / size == 1

def runArmPairRec (n: Nat): Bool := armPairRec (mk n) == n + 1 + n

-- array-copy-tuple-accumulator.sw: the accumulator's array is read again
-- by each step, three steps.
def tallyShared (xs: List (Nat, Nat)) (start: (Array Nat, Nat)): (Array Nat, Nat) :=
  xs.foldLeft start ((acc, count) x => (acc.set x.fst x.snd, count + acc.size))

def tallied (a: Array Nat): Nat := (tallyShared [(0, 1), (1, 2), (2, 3)] (a, 0)).snd

test "tallied charged 3" := tallied.time (mk size) / size == 3

def runTallied (n: Nat): Bool := tallied (mk n) == 3 * n

-- SW-7061: the `pop` is in a `match` lifted out of the step, and the `None`
-- arm returns the old array, so it is still held at the `pop`: one copy a
-- step, three steps.
def drainKeep (start: Array Nat): Array Nat :=
  let drained := (List.range 0 3).foldLeft (start, 0) (state i =>
    match state with
      | (array, total) =>
        match array.pop with
          | Some (rest, x) => (rest, total + x)
          | None => (array, total))
  drained.fst

def drainKept (a: Array Nat): Nat := (drainKeep a).size

test "drainKept charged 3" := drainKept.time (mk size) / size == 3

def runDrainKept (n: Nat): Bool := drainKept (mk n) == n - 3
