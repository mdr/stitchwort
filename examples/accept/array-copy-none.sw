-- Changes that are in place get no `W-ARRAY-COPY`: a fresh array, a
-- parameter at its last use, a `foldLeft` accumulator, a record taken apart
-- and rebuilt, an old version named only in a proof, and a copy made on
-- purpose with `Array.copy` (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Bool, List, Nat, Set)

def freshSet (count: Nat): Array Nat := (Array.replicate count 0).set 0 1

-- Read first, then change: the read holds nothing afterwards.
def bumpAt (array: Array Nat) (i: Nat): Array Nat := array.set i (array.getOr i 0 + 1)

def tally (counts: Array Nat) (xs: List Nat): Array Nat := xs.foldLeft counts (acc x => acc.set x (acc.getOr x 0 + 1))

type Sized = { cells: Array Nat, length: Nat, sized: cells.size = length }

def Sized.mark (table: Sized) (i: Nat): Sized := match table with
  | { cells, length, sized } => { cells = cells.set i 1, length, sized = rewrite Array.sizeSet cells i 1 then sized }

-- A record passed on at its last use to a function that changes its array
-- field, and the result passed on again: `mark` keeps the record's `length`,
-- so its result is unshared when the record it was given is.
def markTwice (table: Sized) (i: Nat): Sized := (table.mark i).mark (i + 1)

def markAll (table: Sized) (xs: List Nat): Sized := xs.foldLeft table (acc x => acc.mark x)

-- Both versions kept on purpose.
def beforeAndAfter (array: Array Nat) (i: Nat): (Array Nat, Array Nat) := (array, array.copy.set i 1)

-- No arrays at all: nothing to analyse.
def double (n: Nat): Nat := n + n

theorem copySame ∀ (array: Array Nat): array.copy = array := Array.copyEq array

test "a copy leaves the original as it was" := beforeAndAfter [0, 0].toArray 1 == ([0, 0].toArray, [0, 1].toArray)

-- Read first, then change, then a `match`: the `match`'s helper is given
-- the read's value, not the array, so the change is the array's last use.
def clearAt (array: Array Nat) (i: Nat) (rest: List Nat): Nat :=
  let told := array.getOr i 0
  let cleared := array.set i 0
  match rest with
    | [] => told
    | _ => told + cleared.size

-- A record holding a set beside its array, threaded through `foldLeft`: the
-- set's insert holds no array, so the record `add` returns is unshared.
type Agenda = { queue: Set Nat, changed: Array Nat }

def Agenda.add (agenda: Agenda) (key: Nat): Agenda := match agenda with
  | { queue, changed } => { queue = queue.insert key, changed = changed.set key 1 }

def fill (keys: List Nat) (start: Agenda): Agenda := keys.foldLeft start (acc key => acc.add key)

-- A `foldLeft` callback whose `match` arm holds an `if` that returns the
-- accumulator in one branch and changes it in the other: the arms never both
-- run, so the change is the array's last use (SW-6630).
type Wake = | Always | Sometimes

def bumpAll (wakes: List Wake) (flag: Bool) (start: Array Nat): Array Nat := wakes.foldLeft start (acc wake =>
  match wake with
    | Always => acc.set 0 1
    | Sometimes => if flag then acc.set 1 1 else acc)

def bumpSome (wakes: List Wake) (start: Array Nat): Array Nat := wakes.foldLeft start (acc wake =>
  match wake with
    | Always => acc.set 0 1
    | Sometimes => acc.set 1 1)

-- The same `if` directly in the callback.
def bumpIf (flag: Bool) (xs: List Nat) (start: Array Nat): Array Nat :=
  xs.foldLeft start (acc x => if flag then acc.set x 1 else acc)

-- A field read with a dot at the record's last use takes the array: the
-- record rebuilt around it, or the field changed and returned (SW-6585).
type Game = { turn: Nat, seen: Array Nat }

def Game.mark (game: Game) (i: Nat): Game := { game | seen = game.seen.set i game.turn }

def Game.marks (game: Game) (i: Nat): Array Nat := game.seen.set i 1

-- A `foldLeft` callback whose accumulator is a tuple pattern: the array is
-- taken out of the pair at its last use, as the runtime does (SW-6644).
def tallyPairs (xs: List (Nat, Nat)) (start: (Array Nat, Nat)): (Array Nat, Nat) :=
  xs.foldLeft start ((acc, count) x => (acc.set x.fst x.snd, count + 1))
