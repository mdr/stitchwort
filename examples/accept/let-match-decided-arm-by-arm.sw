-- A `let` of a `match` whose arms are propositions, used as a `Bool` test:
-- nothing annotated its result, so it is a function returning a
-- proposition, and its `match` isn't a definition yet where it is used. It
-- is decided arm by arm, as a `match` of the same shape whose arms are the
-- arms' decisions, which the kernel checks like any definition (SW-6921).

import Std (Option)

type Shape = | Circle (r: Nat) | Rect (w: Nat) (h: Nat) | Dot

-- Pairs, passed as the test itself.
def firstLess: Option (Nat, Nat) :=
  let less := match | (a, b) => a < b
  [(3, 2), (1, 2), (0, 9)].find less

theorem firstLessFound: firstLess = Some (1, 2) := byComputing

-- The same, through a lambda.
def firstLessLambda: Option (Nat, Nat) :=
  let less := match | (a, b) => a < b
  [(3, 2), (4, 4), (2, 9)].find (p => less p)

theorem firstLessLambdaFound: firstLessLambda = Some (2, 9) := byComputing

-- An `Option`, with an arm that never holds.
def bigOptions (xs: List (Option Nat)): List (Option Nat) :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  xs.filter big

theorem bigOptionsKept: bigOptions [Some 1, None, Some 7, Some 9] = [Some 7, Some 9] := byComputing

-- A type of the program's own, with a conjunction in an arm and a variable
-- of the definition used in the arms.
def wide (xs: List Shape) (limit: Nat): List Shape :=
  let isWide := match
    | Circle r => 2 * r > limit
    | Rect w h => w > limit ∧ h ≤ w
    | Dot => 0 = 1
  xs.filter isWide

theorem wideCount: (wide [Circle 3, Rect 9 2, Rect 2 9, Dot, Circle 1] 4).length = 2 := byComputing

-- Nested patterns, and number patterns.
def nested (xs: List (Option (Nat, Nat))): List (Option (Nat, Nat)) :=
  let ok := (p: Option (Nat, Nat)) =>
    match p with
      | Some (0, b) => b = 3
      | Some (a, b) => a < b
      | None => 0 = 0
  xs.filter ok

theorem nestedCount: (nested [Some (0, 3), Some (0, 4), Some (1, 2), Some (2, 1), None]).length = 3 := byComputing

def odd (xs: List Nat): List Nat :=
  let isOdd := (k: Nat) =>
    match k with
      | 1 => 0 = 0
      | 3 => 0 = 0
      | n => n > 10
  xs.filter isOdd

theorem oddKept: odd [1, 2, 3, 4, 11] = [1, 3, 11] := byComputing

-- An arm that is a call of another `let` of a `match`: decided arm by arm
-- in turn.
def letArm (xs: List (Option Nat)): List (Option Nat) :=
  let small := (k: Nat) =>
    match k with
      | 0 => 0 = 0
      | n => n < 3
  let f := match
    | Some n => small n
    | None => 0 = 1
  xs.filter f

theorem letArmKept: letArm [Some 0, Some 5, None, Some 2] = [Some 0, Some 2] := byComputing

-- A hypothesis whose type mentions the matched variable, refined in each
-- branch as the kernel refines it.
def dependent (o: Option Nat) (h: o ≠ None) (xs: List Nat): List Nat :=
  let f := (k: Nat) =>
    match o with
      | Some n => k < n
      | None => 0 = 1
  xs.filter f

theorem dependentKept: dependent (Some 3) (Option.someNotNone 3) [1, 4, 2] = [1, 2] := byComputing
