-- A membership as a condition is known to what it guards, as a comparison is:
-- `if x ∈ c then a else b` tells `a` that `x ∈ c` and `b` that `x ∉ c`, and
-- the right side of `&&` and `||` knows the left.
import Std (Bag, BiMap, Bool, Int, List, Map, Nat, NonEmptyList, Set, Text)

def member (n: Nat) (xs: List Nat) (use: n ∈ xs → Bool): Bool := n ∈ xs && use (byFacts)

def notMember (n: Nat) (xs: List Nat) (use: n ∉ xs → Bool): Bool := if n ∈ xs then False else use (byFacts)

-- The four ways to say it isn't there each tell both branches.
def written (n: Nat) (xs: List Nat) (out: n ∉ xs → Nat) (within: n ∈ xs → Nat): Nat :=
  if n ∉ xs then out (byFacts) else within (byFacts)

def ascii (n: Nat) (xs: List Nat) (out: n ∉ xs → Nat) (within: n ∈ xs → Nat): Nat :=
  if n !in xs then out (byFacts) else within (byFacts)

def negated (n: Nat) (xs: List Nat) (out: n ∉ xs → Nat) (within: n ∈ xs → Nat): Nat :=
  if !(n ∈ xs) then out (byFacts) else within (byFacts)

def logical (n: Nat) (xs: List Nat) (out: n ∉ xs → Nat) (within: n ∈ xs → Nat): Nat :=
  if ¬(n ∈ xs) then out (byFacts) else within (byFacts)

def writtenSet (n: Nat) (s: Set Nat) (out: n ∉ s → Nat) (within: n ∈ s → Nat): Nat :=
  if n ∉ s then out (byFacts) else within (byFacts)

def asciiSet (n: Nat) (s: Set Nat) (out: n ∉ s → Nat) (within: n ∈ s → Nat): Nat :=
  if n !in s then out (byFacts) else within (byFacts)

def negatedSet (n: Nat) (s: Set Nat) (out: n ∉ s → Nat) (within: n ∈ s → Nat): Nat :=
  if !(n ∈ s) then out (byFacts) else within (byFacts)

def logicalSet (n: Nat) (s: Set Nat) (out: n ∉ s → Nat) (within: n ∈ s → Nat): Nat :=
  if ¬(n ∈ s) then out (byFacts) else within (byFacts)

-- An `auto` argument finds it too, in the branch of `x ∉ c` that fails as well.
def needs (n: Nat) (s: Set Nat) [auto known: n ∈ s]: Nat := n

def needsNot (n: Nat) (s: Set Nat) [auto known: n ∉ s]: Nat := n + 1

def found (n: Nat) (s: Set Nat): Nat := if n ∈ s then needs n s else needsNot n s

def missing (n: Nat) (s: Set Nat): Nat := if n ∉ s then needsNot n s else needs n s

-- Every collection `∈` takes.
def onNonEmpty (n: Nat) (xs: NonEmptyList Nat) (use: n ∈ xs → Bool): Bool := n ∈ xs && use (byFacts)

def onMap (n: Nat) (names: Map Nat Text) (use: n ∈ names → Bool): Bool := n ∈ names && use (byFacts)

def onBag (n: Nat) (items: Bag Nat) (use: n ∈ items → Bool): Bool := n ∈ items && use (byFacts)

def onBiMap (n: Nat) (names: BiMap Nat Text) (use: n ∈ names → Bool): Bool := n ∈ names && use (byFacts)

-- A written range is tested by two comparisons, and `arithmetic` reads it.
def onRange (n: Nat) (within: 3 ≤ n ≤ 8 → Bool): Bool := if n ∈ 3 ..< 9 then within (arithmetic) else False

def onRangeThrough (n: Nat) (within: n < 10 → Bool): Bool := n ∈ 3 ..= 9 && within (arithmetic)

def onIntRange (n: Int) (within: -4 ≤ n → Bool): Bool := if n ∈ -3 ..< 9 then within (arithmetic) else False

def pastRange (n: Nat) (past: 9 ≤ n → Nat): Nat :=
  if n < 3 then 0
  else if n ∈ 3 ..< 9 then 1
  else past (arithmetic)

def outsideRange (n: Nat) (within: 3 ≤ n → Nat): Nat := if n ∉ 3 ..< 9 then 0 else within (arithmetic)

-- What is known is the membership itself, as `if h: n ∈ 3 ..< 9` names it: an
-- `auto` argument and `byFacts` find it, in a conjunction too.
def needsRange (n: Nat) [auto known: n ∈ 3 ..< 9]: Nat := n

def needsOutside (n: Nat) [auto known: n ∉ 3 ..< 9]: Nat := n + 1

def needsIntRange (n: Int) [auto known: n ∈ -3 ..< 9]: Nat := 1

def rangeFound (n: Nat): Nat := if n ∈ 3 ..< 9 then needsRange n else needsOutside n

def rangeMissing (n: Nat): Nat := if n ∉ 3 ..< 9 then needsOutside n else needsRange n

def intRangeFound (n: Int): Nat := if n ∈ -3 ..< 9 then needsIntRange n else 0

def rangeAndSet (n: Nat) (s: Set Nat) (use: n ∈ 3 ..< 9 → Nat): Nat := if n ∈ s && n ∈ 3 ..< 9 then use (byFacts) else 0

def rangeOnLeft (n: Nat) (use: n ∈ 3 ..< 9 → Bool): Bool := n ∈ 3 ..< 9 && use (byFacts)

-- Two comparisons in a proof by computing too: it doesn't make the list.
theorem longRange: (if 200 ∈ 100 ..< 1000000 then 1 else 0) = 1 := byComputing

-- `rewrite` sees one `if`, whether or not a branch uses what it knows.
def plainIf (n: Nat) (s: Set Nat): Nat := if n ∈ s then 1 else 2

def usingIf (n: Nat) (s: Set Nat): Nat :=
  if n ∈ s then
    let known: n ∈ s := byFacts
    1
  else 2

theorem plainRewritten ∀ (n: Nat) (s: Set Nat) (h: plainIf n s = 7): (if n ∈ s then 1 else 2) = 7 := rewrite h

theorem usingRewritten ∀ (n: Nat) (s: Set Nat) (h: usingIf n s = 7): (if n ∈ s then 1 else 2) = 7 := rewrite h

-- `||`, a chain, and an arm's guard.
def orElse (n: Nat) (xs: List Nat) (use: n ∉ xs → Bool): Bool := n ∈ xs || use (byFacts)

def orNot (n: Nat) (xs: List Nat) (use: n ∈ xs → Bool): Bool := n ∉ xs || use (byFacts)

def inBoth (n: Nat) (xs: List Nat) (s: Set Nat) [auto listed: n ∈ xs] [auto known: n ∈ s]: Bool := n != 0

def chain (n: Nat) (xs: List Nat) (s: Set Nat): Bool := n ∈ xs && n ∈ s && inBoth n xs s

def guarded (n: Nat) (s: Set Nat) (use: n ∈ s → Nat): Nat := match n with
  | 0 => 0
  | _ if n ∈ s => use (byFacts)
  | _ => 1

theorem memberRuns: [1, 2, 3].map (n => member n [1, 3] (_ => True)) = [True, False, True] := byComputing
theorem orRuns: [1, 2, 3].map (n => orElse n [1] (_ => n == 3)) = [True, False, True] := byComputing
theorem foundRuns: [1, 2, 3].map (n => found n [1, 3].toSet) = [1, 3, 3] := byComputing
theorem missingRuns: [1, 2, 3].map (n => missing n [1, 3].toSet) = [1, 3, 3] := byComputing
theorem rangeRuns: [2, 3, 8, 9].map (n => onRange n (_ => True)) = [False, True, True, False] := byComputing
theorem guardRuns: [0, 1, 2].map (n => guarded n [2].toSet (_ => 5)) = [0, 1, 5] := byComputing

-- The test is the one it is as a `Bool`: a proof by cases on `s.contains n`
-- goes through.
theorem foundThere ∀ (n: Nat) (s: Set Nat) (there: n ∈ s): found n s = n := match s.contains n with
  | True => byComputing
