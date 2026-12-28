-- A local definition that uses a `let` whose value holds a proof (the bound
-- `auto` finds for `xs.getLt 0`), and that a later `match` needs finished: it
-- is passed to a function in the `match`'s expression. It is finished before
-- the rest of the body together with the proof, which its helper needs because
-- it re-creates the `let`. The same goes for a `let` that it uses through another.

import Std (Bool, List, Nat, Option)

def less (a b: Nat) [auto fits: b ≤ a]: Nat := a - b

def autoUses (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  def weight (x: Nat): Nat := x + m
  match xs.minBy weight with
    | None => 0
    | Some chosen => chosen

theorem autoUsesRuns: autoUses [4, 3] = 3 := byComputing

-- A `let` of a plain value.
def plainUses (xs: List Nat): Nat :=
  let m := xs.length + 1
  def weight (x: Nat): Nat := x + m
  match xs.minBy weight with
    | None => 0
    | Some chosen => chosen

theorem plainUsesRuns: plainUses [4, 3] = 3 := byComputing

-- A proof in a `let` that nothing uses.
def unused (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  def weight (x: Nat): Nat := x + 1
  match xs.minBy weight with
    | None => 0
    | Some chosen => chosen

theorem unusedRuns: unused [4, 3] = 3 := byComputing

-- One local definition uses the other, and both the `let`.
def bothUse (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  def scaled (x: Nat): Nat := x * m
  def weight (x: Nat): Nat := scaled x + m
  match xs.minBy weight with
    | None => 0
    | Some chosen => chosen + scaled 1

theorem bothUseRuns: bothUse [4, 3] = 7 := byComputing

-- Only one the `match` doesn't need uses it.
def anotherUses (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  def scaled (x: Nat): Nat := x * m
  def weight (x: Nat): Nat := x
  match xs.minBy weight with
    | None => 0
    | Some chosen => scaled chosen

theorem anotherUsesRuns: anotherUses [4, 3] = 12 := byComputing

-- Through a second `let`, and a proof about the first.
def throughLets (xs: List Nat) (n: Nat): Nat :=
  let m := less (n + 2) n [fits := Nat.leAddRight n 2]
  let k := less (m + 3) m [fits := Nat.leAddRight m 3]
  let j := k + 1
  def weight (x: Nat): Nat := x + j
  match xs.minBy weight with
    | None => j
    | Some chosen => chosen + m

theorem throughLetsRuns: throughLets [4, 3] 5 = 5 := byComputing

-- The proof is a variable in scope, so it has no theorem of its own.
def fromParameter (xs: List Nat) (a b: Nat) (h: b ≤ a): Nat :=
  let m := less a b
  def weight (x: Nat): Nat := x + m
  match xs.minBy weight with
    | None => m
    | Some chosen => chosen

-- A `match` uses the `let`.
def matchUses (xs: List Nat) (b: Bool): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  let j := match b with
    | True => m
    | False => 0
  def weight (x: Nat): Nat := x
  match xs.minBy weight with
    | None => j
    | Some chosen => chosen + j

theorem matchUsesRuns: matchUses [4, 3] True = 7 := byComputing

-- In an arm of a `match` finished early, and again in one inside it.
def nested (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  def weight (x: Nat): Nat := x + m
  match lightest: xs.minBy weight with
    | None => m
    | Some chosen =>
      def other (y: Nat): Nat := y + m + chosen
      match second: xs.minBy other with
        | None => m
        | Some z => z + chosen

theorem nestedRuns: nested [4, 3] = 6 := byComputing

-- Where the definition calls itself, and the `let` doesn't.
def recursive (xs: List Nat) (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k =>
    let m := less (k + 2) k [fits := Nat.leAddRight k 2]
    def weight (x: Nat): Nat := x + m
    match xs.minBy weight with
      | None => recursive xs k
      | Some chosen => chosen + recursive xs k

theorem recursiveRuns: recursive [4, 3] 2 = 6 := byComputing

-- A `let` that calls the definition keeps back only what uses it.
def besideOwner (xs: List Nat) (n: Nat): Nat := match n with
  | 0 => 1
  | Succ k =>
    let m := besideOwner xs k
    def scaled (x: Nat): Nat := x * m
    def weight (x: Nat): Nat := x
    match xs.minBy weight with
      | None => scaled 0
      | Some chosen => scaled chosen

theorem besideOwnerRuns: besideOwner [4, 3] 2 = 9 := byComputing
