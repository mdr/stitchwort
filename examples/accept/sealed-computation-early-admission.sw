-- A closed computation through sealed definitions (`byComputing` on an
-- equation of `Bag`s, outside `Bag`'s home) in a body that is elaborated a
-- second time: a local definition passed to a function in a `match h: …`
-- (`weight`, below) fails the first attempt, and the next one has what the
-- first finished admitted as helpers. The computation's helper is admitted
-- with them, so a `let` holding one keeps nothing after it out. Each shape
-- is given without the retry (`…Plain`) and with it, so an unrelated line
-- can't make either stop working.

import Std (Bag, List, Nat, Option)

def keep (n: Nat) (h: [7].toBag.take 7 = (Bag.empty: Bag Nat)): Nat := n

-- A `let` of the proof itself.
def proofPlain (xs: List Nat): Nat :=
  let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
  keep xs.length h

theorem proofPlainRuns: proofPlain [4, 5] = 2 := byComputing

def proofRetry (xs: List Nat): Nat :=
  let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
  def weight (x: Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => keep 0 h
    | Some chosen => keep chosen h

theorem proofRetryRuns: proofRetry [4, 5] = 4 := byComputing

-- The same in a theorem.
theorem inTheoremPlain ∀ (xs: List Nat): xs.length = xs.length :=
  let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
  byComputing

theorem inTheoremRetry ∀ (xs: List Nat): xs.length = xs.length :=
  let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
  def weight (x: Nat): Nat := 1
  let least: Nat := match lightest: xs.minBy weight with
    | None => 0
    | Some chosen => chosen
  byComputing

-- The proof inside a `let`'s value.
def inValuePlain (xs: List Nat): Nat :=
  let k := keep 3 byComputing
  xs.length + k

theorem inValuePlainRuns: inValuePlain [4, 5] = 5 := byComputing

def inValueRetry (xs: List Nat): Nat :=
  let k := keep 3 byComputing
  def weight (x: Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => k
    | Some chosen => chosen + k

theorem inValueRetryRuns: inValueRetry [4, 5] = 7 := byComputing

-- With a `let` of a `match` between.
def thenMatchPlain (xs: List Nat) (b: Bool): Nat :=
  let k := keep 3 byComputing
  let j := match b with
    | True => k
    | False => 0
  xs.length + j

theorem thenMatchPlainRuns: thenMatchPlain [4, 5] True = 5 := byComputing

def thenMatchRetry (xs: List Nat) (b: Bool): Nat :=
  let k := keep 3 byComputing
  let j := match b with
    | True => k
    | False => 0
  def weight (x: Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => j
    | Some chosen => chosen + j

theorem thenMatchRetryRuns: thenMatchRetry [4, 5] True = 7 := byComputing

-- With a `match` used as a test, decided arm by arm
-- (`let-match-decided-after-retry.sw`).
def decidedPlain (xs: List (Option Nat)): List (Option Nat) :=
  let k := keep 3 byComputing
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  xs.filter big

theorem decidedPlainKept: decidedPlain [Some 1, None, Some 7, Some 9] = [Some 7, Some 9] := byComputing

def decidedRetry (xs: List (Option Nat)): List (Option Nat) :=
  let k := keep 3 byComputing
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  let kept := xs.filter big
  def weight (x: Option Nat): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

theorem decidedRetryKept: decidedRetry [Some 1, None, Some 7, Some 9] = [Some 7, Some 9] := byComputing

-- The proof in an arm of a `let`'s `match`, which the local definition
-- uses.
def inArmPlain (xs: List Nat) (b: Bool): Nat :=
  let j := match b with
    | True =>
      let k := keep 3 byComputing
      k
    | False => 0
  def weight (x: Nat): Nat := x + j
  (xs.map weight).length + j

theorem inArmPlainRuns: inArmPlain [4, 5] True = 5 := byComputing

def inArmRetry (xs: List Nat) (b: Bool): Nat :=
  let j := match b with
    | True =>
      let k := keep 3 byComputing
      k
    | False => 0
  def weight (x: Nat): Nat := x + j
  match lightest: xs.minBy weight with
    | None => j
    | Some chosen => chosen

theorem inArmRetryRuns: inArmRetry [4, 5] True = 4 := byComputing

-- A local definition that uses the proof.
def usedPlain (xs: List Nat): Nat :=
  let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
  def weight (x: Nat): Nat := keep x h
  (xs.map weight).length

theorem usedPlainRuns: usedPlain [4, 5] = 2 := byComputing

def usedRetry (xs: List Nat): Nat :=
  let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
  def weight (x: Nat): Nat := keep x h
  match lightest: xs.minBy weight with
    | None => 0
    | Some chosen => chosen

theorem usedRetryRuns: usedRetry [4, 5] = 4 := byComputing

-- Two computations, each used by a local definition a `match` needs.
def twicePlain (xs: List Nat): Nat :=
  let k := keep 3 byComputing
  def weight (x: Nat): Nat := x + k
  let m := keep 4 byComputing
  def heavy (x: Nat): Nat := x + m
  (xs.map weight).length + (xs.map heavy).length

theorem twicePlainRuns: twicePlain [4, 5] = 4 := byComputing

def twiceRetry (xs: List Nat): Nat :=
  let k := keep 3 byComputing
  def weight (x: Nat): Nat := x + k
  let m := keep 4 byComputing
  def heavy (x: Nat): Nat := x + m
  match lightest: xs.minBy weight with
    | None => k
    | Some chosen =>
      match heaviest: xs.minBy heavy with
        | None => m
        | Some other => chosen + other

theorem twiceRetryRuns: twiceRetry [4, 5] = 8 := byComputing
