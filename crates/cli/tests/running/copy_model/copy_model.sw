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

-- array-copy-field-read-first.sw: the array is a field, and an item of it is
-- read before the change, in a `let`, an argument or a condition.
def fieldReadFirst (g: Game): Nat :=
  let next := g.cells.getOr 1 0 + 1
  ({ g | cells = g.cells.set 1 next }).cells.getOr 1 0

test "fieldReadFirst charged 0" := fieldReadFirst.time (game size) / size == 0

def runFieldReadFirst (n: Nat): Bool := fieldReadFirst (game n) == 1

def fieldReadInArgument (g: Game): Nat := ({ g | cells = g.cells.set 1 (g.cells.getOr 1 0 + 1) }).cells.getOr 1 0

test "fieldReadInArgument charged 0" := fieldReadInArgument.time (game size) / size == 0

def runFieldReadInArgument (n: Nat): Bool := fieldReadInArgument (game n) == 1

def fieldReadInCondition (g: Game): Nat :=
  if g.cells.getOr 1 0 == 0 then ({ g | cells = g.cells.set 1 7 }).cells.getOr 1 0 else g.turn

test "fieldReadInCondition charged 0" := fieldReadInCondition.time (game size) / size == 0

def runFieldReadInCondition (n: Nat): Bool := fieldReadInCondition (game n) == 7

def innerFieldRead (b: Boxed): Nat :=
  let next := b.inner.left.getOr 1 0 + 1
  ({ b | inner = { b.inner | left = b.inner.left.set 1 next } }).inner.left.getOr 1 0

test "innerFieldRead charged 0" := innerFieldRead.time (boxed size) / size == 0

def runInnerFieldRead (n: Nat): Bool := innerFieldRead (boxed n) == 1

-- Read after the change, by the variable or through the record, it is held.
def fieldReadAfter (g: Game): Nat :=
  let changed := g.cells.set 1 5
  changed.getOr 1 0 + g.cells.getOr 1 0

test "fieldReadAfter charged 1" := fieldReadAfter.time (game size) / size == 1

def runFieldReadAfter (n: Nat): Bool := fieldReadAfter (game n) == 5

def recordReadAfter (g: Game): Nat :=
  let next := g.cells.getOr 1 0 + 1
  let changed := { g | cells = g.cells.set 1 next }
  changed.cells.getOr 1 0 + g.cells.size

test "recordReadAfter charged 1" := recordReadAfter.time (game size) / size == 1

def runRecordReadAfter (n: Nat): Bool := recordReadAfter (game n) == n + 1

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

-- SW-8590: named functions used as values. What `setAt` changes belongs to
-- whoever calls the value made of it, so an array used again is copied.
def setAt (i: Nat) (a: Array Nat): Array Nat := a.set i 1

def callOn (f: a → b) (x: a): b := f x

def sectionShared (a: Array Nat): Nat := (callOn (setAt 0) a).size + a.size

test "sectionShared charged 1" := sectionShared.time (mk size) / size == 1

def runSectionShared (n: Nat): Bool := sectionShared (mk n) == 2 * n

-- The same section, given the array's last use.
def sectionOnly (a: Array Nat): Nat := (callOn (setAt 0) a).size

test "sectionOnly charged 0" := sectionOnly.time (mk size) / size == 0

def runSectionOnly (n: Nat): Bool := sectionOnly (mk n) == n

-- A definition without a parameter for the array it is applied to.
def setFirst: Array Nat → Array Nat := setAt 0

def reducedShared (a: Array Nat): Nat := (setFirst a).size + a.size

test "reducedShared charged 1" := reducedShared.time (mk size) / size == 1

def runReducedShared (n: Nat): Bool := reducedShared (mk n) == 2 * n

def reducedOnly (a: Array Nat): Nat := (setFirst a).size

test "reducedOnly charged 0" := reducedOnly.time (mk size) / size == 0

def runReducedOnly (n: Nat): Bool := reducedOnly (mk n) == n

-- A name for that name, and one with a parameter of its own: calls of them
-- are calls of `setAt`.
def firstAgain: Array Nat → Array Nat := setFirst

def setThe (i: Nat): Array Nat → Array Nat := setAt i

def againShared (a: Array Nat): Nat := (firstAgain a).size + a.size

test "againShared charged 1" := againShared.time (mk size) / size == 1

def runAgainShared (n: Nat): Bool := againShared (mk n) == 2 * n

def againOnly (a: Array Nat): Nat := (firstAgain a).size

test "againOnly charged 0" := againOnly.time (mk size) / size == 0

def runAgainOnly (n: Nat): Bool := againOnly (mk n) == n

def theShared (a: Array Nat): Nat := (setThe 0 a).size + a.size

test "theShared charged 1" := theShared.time (mk size) / size == 1

def runTheShared (n: Nat): Bool := theShared (mk n) == 2 * n

def theOnly (a: Array Nat): Nat := (setThe 0 a).size

test "theOnly charged 0" := theOnly.time (mk size) / size == 0

def runTheOnly (n: Nat): Bool := theOnly (mk n) == n

def passedShared (a: Array Nat): Nat := (callOn setFirst a).size + a.size

test "passedShared charged 1" := passedShared.time (mk size) / size == 1

def runPassedShared (n: Nat): Bool := passedShared (mk n) == 2 * n

def passedOnly (a: Array Nat): Nat := (callOn setFirst a).size

test "passedOnly charged 0" := passedOnly.time (mk size) / size == 0

def runPassedOnly (n: Nat): Bool := passedOnly (mk n) == n

-- A name that holds an array of its own.
def setBeside (other a: Array Nat): Array Nat := (a.set 0 1).set 1 other.size

def beside (other: Array Nat): Array Nat → Array Nat := setBeside other

def besideSame (a: Array Nat): Nat := (beside a a).size

test "besideSame charged 1" := besideSame.time (mk size) / size == 1

def runBesideSame (n: Nat): Bool := besideSame (mk n) == n

-- An instance's method, whose changes the caller sees nothing of.
interface Marks (t: Type) = { mark: t → t }

def markFirst (a: Array t): Array t := match a.get 0 with
  | None => a
  | Some x => a.set 0 x

instance Marks.array: Marks (Array t) := { mark = markFirst }

def methodShared (a: Array Nat): Nat := (Marks.mark a).size + a.size

test "methodShared charged 1" := methodShared.time (mk size) / size == 1

def runMethodShared (n: Nat): Bool := methodShared (mk n) == 2 * n

-- Nine functions that only hand a record on, round a ring: it is held
-- through the call, however long the ring is.
def ring0 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 0, turn = 0 }
  | Succ j => ring1 cells same j

def ring1 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 1, turn = 1 }
  | Succ j => ring2 cells same j

def ring2 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 2, turn = 2 }
  | Succ j => ring3 cells same j

def ring3 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 3, turn = 3 }
  | Succ j => ring4 cells same j

def ring4 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 4, turn = 4 }
  | Succ j => ring5 cells same j

def ring5 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 5, turn = 5 }
  | Succ j => ring6 cells same j

def ring6 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 6, turn = 6 }
  | Succ j => ring7 cells same j

def ring7 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 7, turn = 7 }
  | Succ j => ring8 cells same j

def ring8 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 8, turn = 8 }
  | Succ j => ring0 cells same j

def ringHeld (a: Array Nat): Nat := match { cells = a, turn = 0 } with
  | { cells, turn } =>
    let same: Game := { cells, turn }
    (ring0 cells same (a.size / size - 1)).cells.size

test "ringHeld charged 1" := ringHeld.time (mk size) / size == 1

def runRingHeld (n: Nat): Bool := ringHeld (mk n) == n

-- Rings of 8 and of 12, and a ring of 3 whose functions each hand the record
-- on to a ring of 4 of their own too.

def eight0 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 0, turn = 0 }
  | Succ j => eight1 cells same j

def eight1 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 1, turn = 1 }
  | Succ j => eight2 cells same j

def eight2 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 2, turn = 2 }
  | Succ j => eight3 cells same j

def eight3 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 3, turn = 3 }
  | Succ j => eight4 cells same j

def eight4 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 4, turn = 4 }
  | Succ j => eight5 cells same j

def eight5 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 5, turn = 5 }
  | Succ j => eight6 cells same j

def eight6 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 6, turn = 6 }
  | Succ j => eight7 cells same j

def eight7 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 7, turn = 7 }
  | Succ j => eight0 cells same j

def eightHeld (a: Array Nat): Nat := match { cells = a, turn = 0 } with
  | { cells, turn } =>
    let same: Game := { cells, turn }
    (eight0 cells same (a.size / size - 1)).cells.size

test "eightHeld charged 1" := eightHeld.time (mk size) / size == 1

def runEightHeld (n: Nat): Bool := eightHeld (mk n) == n

def twelve0 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 0, turn = 0 }
  | Succ j => twelve1 cells same j

def twelve1 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 1, turn = 1 }
  | Succ j => twelve2 cells same j

def twelve2 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 2, turn = 2 }
  | Succ j => twelve3 cells same j

def twelve3 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 3, turn = 3 }
  | Succ j => twelve4 cells same j

def twelve4 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 4, turn = 4 }
  | Succ j => twelve5 cells same j

def twelve5 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 5, turn = 5 }
  | Succ j => twelve6 cells same j

def twelve6 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 6, turn = 6 }
  | Succ j => twelve7 cells same j

def twelve7 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 7, turn = 7 }
  | Succ j => twelve8 cells same j

def twelve8 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 8, turn = 8 }
  | Succ j => twelve9 cells same j

def twelve9 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 9, turn = 9 }
  | Succ j => twelve10 cells same j

def twelve10 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 10, turn = 10 }
  | Succ j => twelve11 cells same j

def twelve11 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 11, turn = 11 }
  | Succ j => twelve0 cells same j

def twelveHeld (a: Array Nat): Nat := match { cells = a, turn = 0 } with
  | { cells, turn } =>
    let same: Game := { cells, turn }
    (twelve0 cells same (a.size / size - 1)).cells.size

test "twelveHeld charged 1" := twelveHeld.time (mk size) / size == 1

def runTwelveHeld (n: Nat): Bool := twelveHeld (mk n) == n

def inner0x0 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 0, turn = 0 }
  | Succ j => inner0x1 cells same j

def inner0x1 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 1, turn = 1 }
  | Succ j => inner0x2 cells same j

def inner0x2 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 2, turn = 2 }
  | Succ j => inner0x3 cells same j

def inner0x3 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 3, turn = 3 }
  | Succ j => inner0x0 cells same j

def inner1x0 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 0, turn = 0 }
  | Succ j => inner1x1 cells same j

def inner1x1 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 1, turn = 1 }
  | Succ j => inner1x2 cells same j

def inner1x2 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 2, turn = 2 }
  | Succ j => inner1x3 cells same j

def inner1x3 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 3, turn = 3 }
  | Succ j => inner1x0 cells same j

def inner2x0 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 0, turn = 0 }
  | Succ j => inner2x1 cells same j

def inner2x1 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 1, turn = 1 }
  | Succ j => inner2x2 cells same j

def inner2x2 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 2, turn = 2 }
  | Succ j => inner2x3 cells same j

def inner2x3 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 3, turn = 3 }
  | Succ j => inner2x0 cells same j

def outer0 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 0, turn = 0 }
  | Succ j => if j > 100 then inner0x0 cells same j else outer1 cells same j

def outer1 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 1, turn = 1 }
  | Succ j => if j > 100 then inner1x0 cells same j else outer2 cells same j

def outer2 (cells: Array Nat) (same: Game) (k: Nat): Game := match k with
  | 0 => { cells = cells.set 0 2, turn = 2 }
  | Succ j => if j > 100 then inner2x0 cells same j else outer0 cells same j

def nestedHeld (a: Array Nat): Nat := match { cells = a, turn = 0 } with
  | { cells, turn } =>
    let same: Game := { cells, turn }
    (outer0 cells same (a.size / size - 1)).cells.size

test "nestedHeld charged 1" := nestedHeld.time (mk size) / size == 1

def runNestedHeld (n: Nat): Bool := nestedHeld (mk n) == n

-- A lambda applied where it is written runs as a `let`: what its body changes
-- is charged there.

def pipeKept (a: Array Nat): Nat := (a |> (m => setAt 0 m)).size + a.size

test "pipeKept charged 1" := pipeKept.time (mk size) / size == 1

def runPipeKept (n: Nat): Bool := pipeKept (mk n) == 2 * n

def pipeOnly (a: Array Nat): Nat := (a |> (m => setAt 0 m)).size

test "pipeOnly charged 0" := pipeOnly.time (mk size) / size == 0

def runPipeOnly (n: Nat): Bool := pipeOnly (mk n) == n

def appliedKept (a: Array Nat): Nat := (((_: Nat) => setAt 0 a) 3).size + a.size

test "appliedKept charged 1" := appliedKept.time (mk size) / size == 1

def runAppliedKept (n: Nat): Bool := appliedKept (mk n) == 2 * n

def appliedMatchKept (a: Array Nat): Nat := ((a, 1) |> (match | (x, y) => (setAt y x).size)) + a.size

test "appliedMatchKept charged 1" := appliedMatchKept.time (mk size) / size == 1

def runAppliedMatchKept (n: Nat): Bool := appliedMatchKept (mk n) == 2 * n

-- An instance's method that calls a function on a field of what it is given.
interface Bump (t: Type) = { bump: t → t }

instance Bump.game: Bump Game := { bump = g => { g | cells = setAt 0 g.cells } }

def bumpKept (a: Array Nat): Nat := (Bump.bump ({ cells = a, turn = 1 }: Game)).turn + a.size

test "bumpKept charged 1" := bumpKept.time (mk size) / size == 1

def runBumpKept (n: Nat): Bool := bumpKept (mk n) == n + 1

-- An array read out of an array is shared with whatever was put in, though
-- the array it is read from is new and nothing uses that again.
def firstOf (rows: Array (Array Nat)): Array Nat := rows.getOr 0 (Array.replicate 1 0)

def itemKept (a: Array Nat): Nat := (([a].toArray.getOr 0 (Array.replicate 1 0)).set 0 1).size + a.size

test "itemKept charged 1" := itemKept.time (mk size) / size == 1

def runItemKept (n: Nat): Bool := itemKept (mk n) == 2 * n

def itemThroughKept (a: Array Nat): Nat := ((firstOf [a].toArray).set 0 1).size + a.size

test "itemThroughKept charged 1" := itemThroughKept.time (mk size) / size == 1

def runItemThroughKept (n: Nat): Bool := itemThroughKept (mk n) == 2 * n

def itemReplicatedKept (a: Array Nat): Nat := match (Array.replicate 1 a).get 0 with
  | None => 0
  | Some x => (x.set 0 1).size + a.size

test "itemReplicatedKept charged 1" := itemReplicatedKept.time (mk size) / size == 1

def runItemReplicatedKept (n: Nat): Bool := itemReplicatedKept (mk n) == 2 * n

def itemPoppedKept (a: Array Nat): Nat := match [a].toArray.pop with
  | None => 0
  | Some (_, x) => (x.set 0 1).size + a.size

test "itemPoppedKept charged 1" := itemPoppedKept.time (mk size) / size == 1

def runItemPoppedKept (n: Nat): Bool := itemPoppedKept (mk n) == 2 * n

def itemPairKept (a: Array Nat): Nat := match [(a, 1)].toArray.get 0 with
  | None => 0
  | Some (x, i) => (x.set 0 i).size + a.size

test "itemPairKept charged 1" := itemPairKept.time (mk size) / size == 1

def runItemPairKept (n: Nat): Bool := itemPairKept (mk n) == 2 * n

def itemSetKept (a: Array Nat): Nat :=
  (([Array.replicate 1 0].toArray.set 0 a).getOr 0 (Array.replicate 1 0) |> (x => x.set 0 1)).size + a.size

test "itemSetKept charged 1" := itemSetKept.time (mk size) / size == 1

def runItemSetKept (n: Nat): Bool := itemSetKept (mk n) == 2 * n

def itemReadKept (a: Array Nat): Nat :=
  let rows := [a].toArray
  let row := rows.getOr 0 (Array.replicate 1 0)
  (row.set 0 1).size + a.size

test "itemReadKept charged 1" := itemReadKept.time (mk size) / size == 1

def runItemReadKept (n: Nat): Bool := itemReadKept (mk n) == 2 * n

-- A named function given its first argument, as a fold's step: it is handed
-- the array that the step before it returned, changed or not.
def putUnder (limit: Nat) (a: Array Nat) (i: Nat): Array Nat := if i < limit then a.set i 1 else a

def stepOnly (a: Array Nat): Nat := ([0, 1, 2].foldLeft a (putUnder 2)).size

test "stepOnly charged 0" := stepOnly.time (mk size) / size == 0

def runStepOnly (n: Nat): Bool := stepOnly (mk n) == n

def stepKept (a: Array Nat): Nat := ([0, 1, 2].foldLeft a (putUnder 2)).size + a.size

test "stepKept charged 3" := stepKept.time (mk size) / size == 3

def runStepKept (n: Nat): Bool := stepKept (mk n) == 2 * n

def itemPushedKept (a: Array Nat): Nat :=
  let rows := [a].toArray
  let first := rows.getOr 0 (Array.replicate 1 0)
  let more := rows.push (Array.replicate 1 0)
  ((more.getOr 0 (Array.replicate 1 0)).set 0 1).size + first.size

test "itemPushedKept charged 1" := itemPushedKept.time (mk size) / size == 1

def runItemPushedKept (n: Nat): Bool := itemPushedKept (mk n) == 2 * n

-- Charged more than the machine copies (`KNOWN_GAPS` in copy_model.rs has the
-- machine's count). Above is sound, a time bound proved is still true; a
-- charge below the machine's count never is. `stepInline` and `stepKept` are
-- charged a copy for every step of the fold; `stepCopied` is how to write
-- them so that one copy is charged however many steps there are.

def itemOnly (a: Array Nat): Nat := (([a].toArray.getOr 0 (Array.replicate 1 0)).set 0 1).size

test "itemOnly charged 1" := itemOnly.time (mk size) / size == 1

def runItemOnly (n: Nat): Bool := itemOnly (mk n) == n

def itemTwiceOnly (a: Array Nat): Nat := ((Array.replicate 2 a).getOr 0 (Array.replicate 1 0) |> (x => x.set 0 1)).size

test "itemTwiceOnly charged 1" := itemTwiceOnly.time (mk size) / size == 1

def runItemTwiceOnly (n: Nat): Bool := itemTwiceOnly (mk n) == n

def itemReadTwice (a: Array Nat): Nat :=
  let rows := [a].toArray
  let first := ((rows.getOr 0 (Array.replicate 1 0)).set 0 1).size
  first + ((rows.getOr 0 (Array.replicate 1 0)).set 0 2).size

test "itemReadTwice charged 2" := itemReadTwice.time (mk size) / size == 2

def runItemReadTwice (n: Nat): Bool := itemReadTwice (mk n) == 2 * n

def appliedTwoOnly (a: Array Nat): Nat := (((x y: Array Nat) => setAt x.size y) a a).size

test "appliedTwoOnly charged 1" := appliedTwoOnly.time (mk size) / size == 1

def runAppliedTwoOnly (n: Nat): Bool := appliedTwoOnly (mk n) == n

def pipeReadOnly (a: Array Nat): Nat := (a |> (m => setAt a.size m)).size

test "pipeReadOnly charged 1" := pipeReadOnly.time (mk size) / size == 1

def runPipeReadOnly (n: Nat): Bool := pipeReadOnly (mk n) == n

def stepInline (a: Array Nat): Nat := ([0, 1, 2].foldLeft a (b i => b.set i 1)).size + a.size

test "stepInline charged 3" := stepInline.time (mk size) / size == 3

def runStepInline (n: Nat): Bool := stepInline (mk n) == 2 * n

def stepCopied (a: Array Nat): Nat := match a.copy with | b => ([0, 1, 2].foldLeft b (putUnder 2)).size + a.size

test "stepCopied charged 2" := stepCopied.time (mk size) / size == 2

def runStepCopied (n: Nat): Bool := stepCopied (mk n) == 2 * n

def pushCell (g: Game): Game := { g | cells = g.cells.push 1 }

interface Twice (t: Type) = { twice: t → t }

instance Twice.game: Twice Game := { twice = g => pushCell (pushCell g) }

interface Again (t: Type) = { again: t → t }

instance Again.game: Again Game := { again = pushCell >> pushCell }

def twiceKept (a: Array Nat): Nat := (Twice.twice ({ cells = a, turn = 1 }: Game)).turn + a.size

test "twiceKept charged 2" := twiceKept.time (mk size) / size == 2

def runTwiceKept (n: Nat): Bool := twiceKept (mk n) == n + 1

def composedKept (a: Array Nat): Nat := (Again.again ({ cells = a, turn = 1 }: Game)).turn + a.size

test "composedKept charged 2" := composedKept.time (mk size) / size == 2

def runComposedKept (n: Nat): Bool := composedKept (mk n) == n + 1

-- A callback that changes a parameter after its first: what the array passed
-- relies on is read outside the lambda, not beside its earlier parameters.
def applyTo [t: Type] (h: Nat → t → t) (z: t): t := h 3 z

def applyTo2 [t: Type] (h: Nat → Nat → t → t) (z: t): t := h 3 4 z

def secondKept (a: Array Nat): Nat := (applyTo (x y => y.set x 1) a).size + a.size

test "secondKept charged 1" := secondKept.time (mk size) / size == 1

def runSecondKept (n: Nat): Bool := secondKept (mk n) == 2 * n

def secondOnly (a: Array Nat): Nat := (applyTo (x y => y.set x 1) a).size

test "secondOnly charged 0" := secondOnly.time (mk size) / size == 0

def runSecondOnly (n: Nat): Bool := secondOnly (mk n) == n

def thirdKept (a: Array Nat): Nat := (applyTo2 (_ x y => y.set x 1) a).size + a.size

test "thirdKept charged 1" := thirdKept.time (mk size) / size == 1

def runThirdKept (n: Nat): Bool := thirdKept (mk n) == 2 * n

def secondNamedKept (a: Array Nat): Nat := (applyTo (x y => setAt x y) a).size + a.size

test "secondNamedKept charged 1" := secondNamedKept.time (mk size) / size == 1

def runSecondNamedKept (n: Nat): Bool := secondNamedKept (mk n) == 2 * n

def foldRightKept (a: Array Nat): Nat := ([1].foldRight a (x y => y.set x 1)).size + a.size

test "foldRightKept charged 1" := foldRightKept.time (mk size) / size == 1

def runFoldRightKept (n: Nat): Bool := foldRightKept (mk n) == 2 * n

def foldRightOnly (a: Array Nat): Nat := ([1, 2].foldRight a (x y => y.set x 1)).size

test "foldRightOnly charged 0" := foldRightOnly.time (mk size) / size == 0

def runFoldRightOnly (n: Nat): Bool := foldRightOnly (mk n) == n

def foldRightOptionKept (a: Array Nat): Nat := match [1].foldRight (Some a) (x y => y.map (b => b.set x 1)) with
  | Some b => b.size + a.size
  | None => 0

test "foldRightOptionKept charged 1" := foldRightOptionKept.time (mk size) / size == 1

def runFoldRightOptionKept (n: Nat): Bool := foldRightOptionKept (mk n) == 2 * n

-- A `let` made by a change, changed again in a `match`: the runtime gives the
-- `match` the caller's array, which is still held where it is used after.
def pushSize (b: Array Nat) (k: Nat): Nat := (b.push k).size

def letMatchKept (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  let r := match o with
    | Some k => (b.push k).size
    | None => 0
  r + b.size

test "letMatchKept charged 1" := letMatchKept.time (mk size) / size == 1

def runLetMatchKept (n: Nat): Bool := letMatchKept (mk n) == 2 * n + 1

def letMatchOperand (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  (match o with
    | Some k => (b.push k).size
    | None => 0)
    + b.size

test "letMatchOperand charged 1" := letMatchOperand.time (mk size) / size == 1

def runLetMatchOperand (n: Nat): Bool := letMatchOperand (mk n) == 2 * n + 1

def letMatchCalled (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  let r := match o with
    | Some k => pushSize b k
    | None => 0
  r + b.size

test "letMatchCalled charged 1" := letMatchCalled.time (mk size) / size == 1

def runLetMatchCalled (n: Nat): Bool := letMatchCalled (mk n) == 2 * n + 1

def letMatchPushed (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  let r := match o with
    | Some k => (b.push k).size
    | None => 0
  r + (b.push 9).size

test "letMatchPushed charged 1" := letMatchPushed.time (mk size) / size == 1

def runLetMatchPushed (n: Nat): Bool := letMatchPushed (mk n) == 2 * n + 2

def letPushMatchSet (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.push 1
  let r := match o with
    | Some k => (b.set 0 k).size
    | None => 0
  r + (b.push 9).size

test "letPushMatchSet charged 1" := letPushMatchSet.time (mk size) / size == 1

def runLetPushMatchSet (n: Nat): Bool := letPushMatchSet (mk n) == 2 * n + 3

def letLetMatch (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  let c := b.push 1
  let r := match o with
    | Some k => (c.push k).size
    | None => 0
  r + c.size

test "letLetMatch charged 1" := letLetMatch.time (mk size) / size == 1

def runLetLetMatch (n: Nat): Bool := letLetMatch (mk n) == 2 * n + 3

def letIfMatch (a: Array Nat): Nat :=
  let o := a.get 1
  let b := if a.size == 3 then a.set 0 5 else a.push 1
  let r := match o with
    | Some k => (b.push k).size
    | None => 0
  r + b.size

test "letIfMatch charged 1" := letIfMatch.time (mk size) / size == 1

def runLetIfMatch (n: Nat): Bool := letIfMatch (mk n) == 2 * n + 3

def letMatchReturned (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  let r := match o with
    | Some k => b.push k
    | None => b
  r.size + b.size

test "letMatchReturned charged 1" := letMatchReturned.time (mk size) / size == 1

def runLetMatchReturned (n: Nat): Bool := letMatchReturned (mk n) == 2 * n + 1

def letMatchInFold (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  [1, 2, 3].foldLeft 0 (acc x =>
    acc
      + (match o with
        | Some _ => (b.push x).size
        | None => 0))

test "letMatchInFold charged 3" := letMatchInFold.time (mk size) / size == 3

def runLetMatchInFold (n: Nat): Bool := letMatchInFold (mk n) == 3 * n + 3

def letMatchFoldReturned (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  [1, 2, 3, 4, 5].foldLeft 0 (acc x =>
    acc
      + ((match o with
        | Some _ => b
        | None => Array.replicate 1 0).push x).size)

test "letMatchFoldReturned charged 5" := letMatchFoldReturned.time (mk size) / size == 5

def runLetMatchFoldReturned (n: Nat): Bool := letMatchFoldReturned (mk n) == 5 * n + 5

def letLocalKept (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  def go (k: Nat): Nat := (b.push k).size
  go 1 + b.size

test "letLocalKept charged 1" := letLocalKept.time (mk size) / size == 1

def runLetLocalKept (n: Nat): Bool := letLocalKept (mk n) == 2 * n + 1

def letMatchOnly (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  match o with
    | Some k => (b.push k).size
    | None => 0

test "letMatchOnly charged 0" := letMatchOnly.time (mk size) / size == 0

def runLetMatchOnly (n: Nat): Bool := letMatchOnly (mk n) == n + 1

def letMatchThenOnly (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.push 1
  let c := match o with
    | Some k => b.push k
    | None => b
  (c.push 2).size

test "letMatchThenOnly charged 0" := letMatchThenOnly.time (mk size) / size == 0

def runLetMatchThenOnly (n: Nat): Bool := letMatchThenOnly (mk n) == n + 3

def letSetMatchSet (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  let r := match o with
    | Some k => (b.set k 1).size
    | None => 0
  r + b.size

test "letSetMatchSet charged 1" := letSetMatchSet.time (mk size) / size == 1

def runLetSetMatchSet (n: Nat): Bool := letSetMatchSet (mk n) == 2 * n

def letPushMatchPush (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.push 5
  let r := match o with
    | Some k => (b.push k).size
    | None => 0
  r + b.size

test "letPushMatchPush charged 1" := letPushMatchPush.time (mk size) / size == 1

def runLetPushMatchPush (n: Nat): Bool := letPushMatchPush (mk n) == 2 * n + 3

def letTwoMatchSet (a: Array Nat): Nat :=
  let o := a.get 1
  let b := (a.set 0 5).push 1
  let r := match o with
    | Some k => (b.set k 1).size
    | None => 0
  r + b.size

test "letTwoMatchSet charged 1" := letTwoMatchSet.time (mk size) / size == 1

def runLetTwoMatchSet (n: Nat): Bool := letTwoMatchSet (mk n) == 2 * n + 2

def letSetMatchSetOnly (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  match o with
    | Some k => (b.set k 1).size
    | None => 0

test "letSetMatchSetOnly charged 0" := letSetMatchSetOnly.time (mk size) / size == 0

def runLetSetMatchSetOnly (n: Nat): Bool := letSetMatchSetOnly (mk n) == n

def letPairMatch (a: Array Nat): Nat :=
  let o := a.get 1
  let p := (a.set 0 5, 1)
  let r := match o with
    | Some k => (p.fst.push k).size
    | None => 0
  r + p.fst.size

test "letPairMatch charged 1" := letPairMatch.time (mk size) / size == 1

def runLetPairMatch (n: Nat): Bool := letPairMatch (mk n) == 2 * n + 1

def letMatchFold (a: Array Nat): Nat :=
  let o := a.get 1
  let b := a.set 0 5
  let r := match o with
    | Some k => [1, 2].foldLeft 0 (acc x => acc + (b.push x).size)
    | None => 0
  r + b.size

test "letMatchFold charged 2" := letMatchFold.time (mk size) / size == 2

def runLetMatchFold (n: Nat): Bool := letMatchFold (mk n) == 3 * n + 2

-- The same, with the array inside a pair or a record the `let` makes, and
-- with a `let` nothing reads, which changes nothing.
type BoxedArray = { arr: Array Nat, tag: Nat }

def letPairMatchSet (a: Array Nat): Nat :=
  let o := a.get 1
  let e := (a.push 1, 1)
  let r := match o with
    | Some k => e.fst.set 1 3
    | None => e.fst
  r.size + e.fst.size

test "letPairMatchSet charged 1" := letPairMatchSet.time (mk size) / size == 1

def runLetPairMatchSet (n: Nat): Bool := letPairMatchSet (mk n) == 2 * n + 2

def letRecordMatchSwap (a: Array Nat): Nat :=
  let o := a.get 1
  let e := ({ arr = a.push 1, tag = 1 }: BoxedArray)
  let r := match o with
    | Some k => (e.arr.swap 0 1).size
    | None => 0
  r + e.arr.size

test "letRecordMatchSwap charged 1" := letRecordMatchSwap.time (mk size) / size == 1

def runLetRecordMatchSwap (n: Nat): Bool := letRecordMatchSwap (mk n) == 2 * n + 2

def letSetMatchSwap (a: Array Nat): Nat :=
  let o := a.get 1
  let e := a.set 1 3
  let r := match o with
    | Some k => e.swap 0 1
    | None => e
  r.size + e.size

test "letSetMatchSwap charged 1" := letSetMatchSwap.time (mk size) / size == 1

def runLetSetMatchSwap (n: Nat): Bool := letSetMatchSwap (mk n) == 2 * n

def letPushRecordMatch (a: Array Nat): Nat :=
  let o := a.get 1
  let e := a.push 2
  let r := match ({ arr = Array.replicate 1 0, tag = 1 }: BoxedArray) with | { arr, tag } => (e.swap 0 tag).size
  r + e.size

test "letPushRecordMatch charged 1" := letPushRecordMatch.time (mk size) / size == 1

def runLetPushRecordMatch (n: Nat): Bool := letPushRecordMatch (mk n) == 2 * n + 2

def letSetMatchPush (a: Array Nat): Nat :=
  let o := a.get 1
  let e := a.set 1 3
  let r := match o with
    | Some k => (e.push 1).size
    | None => 0
  r + e.size

test "letSetMatchPush charged 1" := letSetMatchPush.time (mk size) / size == 1

def runLetSetMatchPush (n: Nat): Bool := letSetMatchPush (mk n) == 2 * n + 1

def unreadLetPairMatchSet (a: Array Nat): Nat :=
  let o := a.get 1
  let u := 3
  let e := (a.push 1, 1)
  let r := match o with
    | Some k => e.fst.set 1 3
    | None => e.fst
  r.size + e.fst.size

test "unreadLetPairMatchSet charged 1" := unreadLetPairMatchSet.time (mk size) / size == 1

def runUnreadLetPairMatchSet (n: Nat): Bool := unreadLetPairMatchSet (mk n) == 2 * n + 2

def unreadLetMatchOnly (a: Array Nat): Nat :=
  let o := a.get 1
  let u := 3
  let e := a.set 0 5
  match o with
    | Some k => (e.set k 1).size
    | None => 0

test "unreadLetMatchOnly charged 0" := unreadLetMatchOnly.time (mk size) / size == 0

def runUnreadLetMatchOnly (n: Nat): Bool := unreadLetMatchOnly (mk n) == n

-- An array inside a list, changed by a callback or matched out of it: no
-- path names it to a caller that shares the list, so the change is charged
-- where it is made, also where the list isn't used again (SW-6014).
def setEach (rows: List (Array Nat)): List (Array Nat) := rows.map (row => row.set 1 9)

def setAll (rows: List (Array Nat)) (i: Nat): List (Array Nat) := match rows with
  | [] => []
  | [row, ..rest] => [row.set i 9, ..setAll rest i]

def rowSizes (rows: List (Array Nat)): Nat := rows.foldLeft 0 (acc row => acc + row.size)

def eachOnly (a: Array Nat): Nat := rowSizes (setEach [a])

test "eachOnly charged 1" := eachOnly.time (mk size) / size == 1

def runEachOnly (n: Nat): Bool := eachOnly (mk n) == n

def eachKept (a: Array Nat): Nat :=
  let rows := [a]
  rowSizes (setEach rows) + rowSizes rows

test "eachKept charged 1" := eachKept.time (mk size) / size == 1

def runEachKept (n: Nat): Bool := eachKept (mk n) == 2 * n

def allOnly (a: Array Nat): Nat := rowSizes (setAll [a] 1)

test "allOnly charged 1" := allOnly.time (mk size) / size == 1

def runAllOnly (n: Nat): Bool := allOnly (mk n) == n

def allKept (a: Array Nat): Nat :=
  let rows := [a]
  rowSizes (setAll rows 1) + rowSizes rows

test "allKept charged 1" := allKept.time (mk size) / size == 1

def runAllKept (n: Nat): Bool := allKept (mk n) == 2 * n

-- A record read again, as a whole or through the array's own field, between
-- the `match` that took the array out of it and the change: once the read is
-- over it holds nothing. Read after the change, it holds the array (SW-9241).
def matchReadAgain (a: Array Nat): Nat :=
  let p := (a, 1)
  match p with
    | (cells, n) =>
      let next := p.fst.getOr 1 0 + n
      (cells.set 1 next).size

test "matchReadAgain charged 0" := matchReadAgain.time (mk size) / size == 0

def runMatchReadAgain (n: Nat): Bool := matchReadAgain (mk n) == n

def pairSize (p: (Array Nat, Nat)): Nat := p.fst.size + p.snd

def matchReadWhole (a: Array Nat): Nat :=
  let p := (a, 1)
  match p with
    | (cells, n) =>
      let next := pairSize p
      (cells.set 1 next).size + n

test "matchReadWhole charged 0" := matchReadWhole.time (mk size) / size == 0

def runMatchReadWhole (n: Nat): Bool := matchReadWhole (mk n) == n + 1

def matchReadAfter (a: Array Nat): Nat :=
  let p := (a, 1)
  match p with
    | (cells, n) =>
      let next := cells.set 1 n
      next.size + p.fst.getOr 1 0

test "matchReadAfter charged 1" := matchReadAfter.time (mk size) / size == 1

def runMatchReadAfter (n: Nat): Bool := matchReadAfter (mk n) == n + (mk n).getOr 1 0
