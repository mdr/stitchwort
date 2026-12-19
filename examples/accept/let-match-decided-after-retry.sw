-- A `let` of a `match` whose arms are propositions, used as a `Bool` test,
-- in a body that is elaborated a second time: a local definition passed to
-- a function in a `match h: …` (`weight`, below) fails the first attempt,
-- and the next one has the body's `match`es admitted as helpers. The test
-- is decided arm by arm all the same, whether the failure comes after the
-- use (the `…Retry` definitions) or between the `let` and the use
-- (`…Between`), so an unrelated line can't make it stop working (SW-6966).
-- `let-match-decided-arm-by-arm.sw` has the same tests without the retry.

import Std (DecEq, Option)

type Shape = | Circle (r: Nat) | Rect (w: Nat) (h: Nat) | Dot

-- Pairs, passed as the test itself.
def firstLessRetry (pairs: List (Nat, Nat)): Option (Nat, Nat) :=
  let less := match | (a, b) => a < b
  let found := pairs.find less
  def weight (p: (Nat, Nat)): Nat := 1
  match lightest: pairs.minBy weight with
    | None => found
    | Some chosen => found

theorem firstLessRetryFound: firstLessRetry [(3, 2), (1, 2), (0, 9)] = Some (1, 2) := byComputing

-- An `Option`, with an arm that never holds.
def bigOptionsRetry (xs: List (Option Nat)): List (Option Nat) :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  let kept := xs.filter big
  def weight (x: Option Nat): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem bigOptionsRetryKept: bigOptionsRetry [Some 1, None, Some 7, Some 9] = [Some 7, Some 9] := byComputing

def bigOptionsBetween (xs: List (Option Nat)): List (Option Nat) :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  def weight (x: Option Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => xs.filter big
    | Some chosen => xs.filter big

theorem bigOptionsBetweenKept: bigOptionsBetween [Some 1, None, Some 7, Some 9] = [Some 7, Some 9] := byComputing

-- The same, through a lambda.
def bigLambdaRetry (xs: List (Option Nat)): List (Option Nat) :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  let kept := xs.filter (o => big o)
  def weight (x: Option Nat): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem bigLambdaRetryKept: bigLambdaRetry [Some 1, None, Some 7, Some 9] = [Some 7, Some 9] := byComputing

-- A type of the program's own, with a conjunction in an arm and a variable
-- of the definition used in the arms.
def wideRetry (xs: List Shape) (limit: Nat): List Shape :=
  let isWide := match
    | Circle r => 2 * r > limit
    | Rect w h => w > limit ∧ h ≤ w
    | Dot => 0 = 1
  let kept := xs.filter isWide
  def weight (s: Shape): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem wideRetryCount: (wideRetry [Circle 3, Rect 9 2, Rect 2 9, Dot, Circle 1] 4).length = 2 := byComputing

def wideBetween (xs: List Shape) (limit: Nat): List Shape :=
  let isWide := match
    | Circle r => 2 * r > limit
    | Rect w h => w > limit ∧ h ≤ w
    | Dot => 0 = 1
  def weight (s: Shape): Nat := 1
  match lightest: xs.minBy weight with
    | None => xs.filter isWide
    | Some chosen => xs.filter isWide

theorem wideBetweenCount: (wideBetween [Circle 3, Rect 9 2, Rect 2 9, Dot, Circle 1] 4).length = 2 := byComputing

-- Nested patterns, and number patterns.
def nestedRetry (xs: List (Option (Nat, Nat))): List (Option (Nat, Nat)) :=
  let ok := (p: Option (Nat, Nat)) =>
    match p with
      | Some (0, b) => b = 3
      | Some (a, b) => a < b
      | None => 0 = 0
  let kept := xs.filter ok
  def weight (p: Option (Nat, Nat)): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem nestedRetryCount: (nestedRetry [Some (0, 3), Some (0, 4), Some (1, 2), Some (2, 1), None]).length = 3 :=
  byComputing

def oddRetry (xs: List Nat): List Nat :=
  let isOdd := (k: Nat) =>
    match k with
      | 1 => 0 = 0
      | 3 => 0 = 0
      | n => n > 10
  let kept := xs.filter isOdd
  def weight (n: Nat): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem oddRetryKept: oddRetry [1, 2, 3, 4, 11] = [1, 3, 11] := byComputing

-- An arm that is a call of another `let` of a `match`: decided arm by arm
-- in turn.
def letArmRetry (xs: List (Option Nat)): List (Option Nat) :=
  let small := (k: Nat) =>
    match k with
      | 0 => 0 = 0
      | n => n < 3
  let f := match
    | Some n => small n
    | None => 0 = 1
  let kept := xs.filter f
  def weight (x: Option Nat): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem letArmRetryKept: letArmRetry [Some 0, Some 5, None, Some 2] = [Some 0, Some 2] := byComputing

def letArmBetween (xs: List (Option Nat)): List (Option Nat) :=
  let small := (k: Nat) =>
    match k with
      | 0 => 0 = 0
      | n => n < 3
  let f := match
    | Some n => small n
    | None => 0 = 1
  def weight (x: Option Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => xs.filter f
    | Some chosen => xs.filter f

theorem letArmBetweenKept: letArmBetween [Some 0, Some 5, None, Some 2] = [Some 0, Some 2] := byComputing

-- A hypothesis whose type mentions the matched variable, refined in each
-- branch as the kernel refines it.
def dependentRetry (o: Option Nat) (h: o ≠ None) (xs: List Nat): List Nat :=
  let f := (k: Nat) =>
    match o with
      | Some n => k < n
      | None => 0 = 1
  let kept := xs.filter f
  def weight (n: Nat): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem dependentRetryKept: dependentRetry (Some 3) (Option.someNotNone 3) [1, 4, 2] = [1, 2] := byComputing

def dependentBetween (o: Option Nat) (h: o ≠ None) (xs: List Nat): List Nat :=
  let f := (k: Nat) =>
    match o with
      | Some n => k < n
      | None => 0 = 1
  def weight (n: Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => xs.filter f
    | Some chosen => xs.filter f

theorem dependentBetweenKept: dependentBetween (Some 3) (Option.someNotNone 3) [1, 4, 2] = [1, 2] := byComputing

-- An arm decided by an instance of the surroundings, which the `match`
-- itself doesn't use: without a retry, with one after the use, and with
-- one before it.
def keep [a: Type] [auto eq: DecEq a] (xs: List (Option a)) (x: a): List (Option a) :=
  let isX := match
    | Some y => y = x
    | None => 1 = 2
  xs.filter isX

theorem keepKept: keep [Some 1, None, Some 2, Some 1] 1 = [Some 1, Some 1] := byComputing

def keepRetry [a: Type] [auto eq: DecEq a] (xs: List (Option a)) (x: a): List (Option a) :=
  let isX := match
    | Some y => y = x
    | None => 1 = 2
  let kept := xs.filter isX
  def weight (o: Option a): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem keepRetryKept: keepRetry [Some 1, None, Some 2, Some 1] 1 = [Some 1, Some 1] := byComputing

def keepBetween [a: Type] [auto eq: DecEq a] (xs: List (Option a)) (x: a): List (Option a) :=
  let isX := match
    | Some y => y = x
    | None => 1 = 2
  def weight (o: Option a): Nat := 1
  match lightest: xs.minBy weight with
    | None => xs.filter isX
    | Some chosen => xs.filter isX

theorem keepBetweenKept: keepBetween [Some 1, None, Some 2, Some 1] 1 = [Some 1, Some 1] := byComputing

-- A test of something that isn't a variable, in an `if`: the same three.
def size (xs: List (Option Nat)) (choose: List (Option Nat) → Option Nat): Nat :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  if big (choose xs) then 1 else 0

theorem sizeOne: size [Some 9] (xs => Some 9) = 1 := byComputing

def sizeRetry (xs: List (Option Nat)) (choose: List (Option Nat) → Option Nat): Nat :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  let n := if big (choose xs) then 1 else 0
  def weight (x: Option Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => n
    | Some chosen => n

theorem sizeRetryOne: sizeRetry [Some 9] (xs => Some 9) = 1 := byComputing

def sizeBetween (xs: List (Option Nat)) (choose: List (Option Nat) → Option Nat): Nat :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  def weight (x: Option Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => 0
    | Some chosen => if big (choose xs) then 1 else 0

theorem sizeBetweenOne: sizeBetween [Some 9] (xs => Some 9) = 1 := byComputing
