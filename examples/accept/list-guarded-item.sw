-- Guarded items: `if c => x` among a list literal's items is there only when
-- `c` holds, and `if c => ..xs` joins `xs` in only then
-- (docs/proposals/collection-literals.md §5.4). Each is the spread
-- `..(if c then [x] else [])` written by hand, the same term, so each
-- `…ByHand` definition has the same hash as the one beside it.
import Std (List, Nat, NonEmptyList, Text)

def middle (c: Bool): List Nat := [1, if c => 2, 3]

def middleByHand (c: Bool): List Nat := [1, ..(if c then [2] else []), 3]

test "middle" := middle True == [1, 2, 3] && middle False == [1, 3]

-- Last, it is the tail of a `Cons` chain.
def last (c: Bool): List Nat := [1, if c => 2]

def lastByHand (c: Bool): List Nat := [1, ..(if c then [2] else [])]

theorem lastFalse: last False = [1] := byComputing

-- Alone, and first.
def alone (c: Bool): List Nat := [if c => 1]

def aloneByHand (c: Bool): List Nat := [..(if c then [1] else [])]

def first (c: Bool): List Nat := [if c => 0, 1]

def firstByHand (c: Bool): List Nat := [..(if c then [0] else []), 1]

-- A spread as the item.
def spreadItem (c: Bool) (xs: List Nat): List Nat := [0, if c => ..xs, 9]

def spreadItemByHand (c: Bool) (xs: List Nat): List Nat := [0, ..(if c then xs else []), 9]

test "spreadItem" := spreadItem True [1, 2] == [0, 1, 2, 9] && spreadItem False [1, 2] == [0, 9]

-- Several, and beside spreads.
def flags (verbose quiet: Bool) (rest: List Text): List Text := ["run", if verbose => "-v", if quiet => "-q", ..rest]

def flagsByHand (verbose quiet: Bool) (rest: List Text): List Text :=
  ["run", ..(if verbose then ["-v"] else []), ..(if quiet then ["-q"] else []), ..rest]

test "flags" := flags True False ["x"] == ["run", "-v", "x"]

-- `if h: c` names the proof of the condition for the item, as a
-- comprehension's guard does.
def before (n: Nat) (positive: n > 0): Nat := n - 1

def around (n: Nat): List Nat := [if h: n > 0 => before n h, n]

def aroundByHand (n: Nat): List Nat := [..(if h: n > 0 then [before n h] else []), n]

test "around" := around 5 == [4, 5] && around 0 == [0]

-- A comma after the item starts the next item, which is always there.
def comma (c: Bool): List Nat := [if c => 1, 2]

test "comma" := comma False == [2]

-- `if … then … else` is still an expression item.
def chosen (c: Bool): List Nat := [if c then 1 else 2, 3]

test "chosen" := chosen False == [2, 3]

-- Where a `NonEmptyList` is expected, a guarded item counts as a spread: the
-- head is the first plain item.
def nonEmpty (c: Bool): NonEmptyList Nat := [0, if c => 1, 2]

test "nonEmpty" := nonEmpty False == [0, 2]

-- Broken over lines, one item a line.
def long (a b: Bool): List Text := [
  "the first item of a list too long for one line",
  if a => "a second, there only when a holds",
  if b => ..["and two more", "when b holds"]
]

test "long" := long False True == ["the first item of a list too long for one line", "and two more", "when b holds"]
