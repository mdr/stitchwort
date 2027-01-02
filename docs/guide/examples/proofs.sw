-- Chapter 10: proofs.
import Std (
  CommutativeRing,
  Char,
  Cost,
  Effect,
  Eq,
  Exists,
  Fail,
  Fin,
  Function,
  Iff,
  Int,
  List,
  Mod,
  Nat,
  Option,
  Parse,
  Quot,
  Result,
  Set,
  State,
  Text,
  Throw,
  Vec,
  Void,
  auto,
  byDecision
)
import Std.Cost (O)
import Std.Exists (Witness)

-- begin byComputing
def double (n: Nat): Nat := n + n

theorem doubleFour: double 4 = 8 := byComputing

theorem zeroPlus ∀ (n: Nat): 0 + n = n := byComputing
-- end byComputing

-- begin fields
type Point = { x: Int, y: Int }

def mirror: Point → Point
  | { x, y } => { x = y, y = x }

theorem mirrorTwice ∀ (p: Point): mirror (mirror p) = p := byComputing

def flip: (a, b) → (b, a)
  | (first, second) => (second, first)

theorem flipFirst ∀ (pair: (Nat, Text)): (flip pair).fst = pair.snd := byComputing

theorem pairOfHalves ∀ (pair: (Nat, Text)): (pair.fst, pair.snd) = pair := byComputing
-- end fields

-- begin induction
theorem timesOne ∀ (n: Nat): n * 1 = n := match n with
  | Zero => byComputing
  | Succ k => Eq.cong Succ (timesOne k)
-- end induction

-- begin lists
def mapList (f: a → b): List a → List b
  | [] => []
  | [x, ..rest] => [f x, ..mapList f rest]

theorem lengthMapList ∀ (f: a → b) (xs: List a): (mapList f xs).length = xs.length := match xs with
  | [] => byComputing
  | [x, ..rest] => Eq.cong Succ (lengthMapList f rest)
-- end lists

-- begin rewrite
theorem swapTimesOne ∀ (a b: Nat): (a + b) * 1 = b + a := rewrite Nat.mulOne (a + b), Nat.addComm a b
-- end rewrite

-- begin rewrite-repeatedly
theorem regroup ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = xs ++ (ys ++ zs) :=
  rewrite repeatedly [List.appendAssoc, List.appendNil]

theorem joined ∀ (xs ys: List Nat) (h: xs ++ ys = ys): (xs ++ []) ++ ys = ys := rewrite repeatedly [List.appendNil]
-- end rewrite-repeatedly

-- begin rule-sets
rules appends := [List.appendAssoc, List.appendNil]

theorem regroupFrom ∀ (xs ys zs: List Nat) (h: ys = zs): (xs ++ ys) ++ [] = xs ++ zs := rewrite repeatedly [h, appends]

theorem fromFact ∀ (xs ys: List Nat) (h: (xs ++ ys) ++ [] = [1]): xs ++ ys = [1] :=
  rewrite repeatedly [appends] at h then h
-- end rule-sets

-- begin calc
theorem chain ∀ (a b c: Nat) (ab: a = b) (bc: b ≤ c) (small: c < 10): a < 10 := calc a
  _ = b := ab
  _ ≤ c := bc
  _ < 10 := small
-- end calc

-- begin calc-iff
theorem memChain ∀ (x: Nat) (xs ys: List Nat) (same: x ∈ xs ↔ x ∈ ys) (small: x ∈ ys ↔ x < 3): x ∈ xs ↔ x < 3 :=
  calc (x ∈ xs)
    _ ↔ (x ∈ ys) := same
    _ ↔ (x < 3) := small
-- end calc-iff

-- begin stated
theorem swappedSum ∀ (a b c: Nat): (a + b) * 1 + c = b + a + c :=
  let swapped: (a + b) * 1 = b + a := rewrite Nat.mulOne (a + b), Nat.addComm a b
  rewrite swapped
-- end stated

-- begin arithmetic
theorem roomForOne ∀ (x y: Nat) (before: x < y) (limit: y ≤ 10): x + 1 ≤ 10 := arithmetic

theorem twiceIsDouble ∀ (n: Nat): double n = 2 * n := arithmetic

theorem stepBack ∀ (n: Nat) (x: Int) (h: x < n.toInt): x - 1 < n.toInt - 1 := arithmetic

theorem thirdOfTriple ∀ (k: Int): (3 * k) / 3 = k := arithmetic

theorem sizeOfSum ∀ (x y: Int): (x + y).natAbs ≤ x.natAbs + y.natAbs := arithmetic
-- end arithmetic

-- begin omega-logic
def isNeighbour (a b: Nat): Bool := a + 1 == b || b + 1 == a

theorem neighboursDiffer ∀ (a b: Nat) (near: isNeighbour a b = True): a != b := arithmetic

theorem nearZero ∀ (a: Nat) (h: a ≤ 1): a = 0 ∨ a = 1 := arithmetic
-- end omega-logic

-- begin ring
theorem squareOfSum ∀ (a b: Nat): (a + b) * (a + b) = a * a + 2 * a * b + b * b := algebra

theorem areaGrows ∀ (w h: Nat): (w + 1) * (h + 1) = w * h + w + h + 1 := algebra

theorem pairCount ∀ (n p: Nat) (twice: p + p + n = n * n): (n + p) + (n + p) + Succ n = Succ n * Succ n :=
  algebra [twice]
-- end ring

-- begin ring-coefficients
theorem scaledUp ∀ (a b: Int) (half: a = 2 * b): 4 * a = 8 * b := algebra [4 * half]

theorem bothScaled ∀ (x y k: Int) (sum: x + y = 10) (gap: x - y = 2): 2 * k * x = 12 * k := algebra [k * sum, k * gap]

theorem turnedRound ∀ (a b: Int) (h: a = b + 1): b - a = -1 := algebra [-h]
-- end ring-coefficients

-- begin ring-commutative
theorem butterfly ∀ [n: Nat] (u v w x: Mod n): (u + v * w) * x = u * x + v * w * x := algebra

theorem cube ∀ [n: Nat] (a b: Mod n): Mod.pow (a + b) 3 = Mod.pow a 3 + 3 * a * b * (a + b) + Mod.pow b 3 := algebra

theorem squareFrom ∀ [n: Nat] (a b c: Mod n) (h: a = b + c): a * a = b * b + 2 * b * c + c * c :=
  algebra [(a + b + c) * h]

theorem differenceOfSquares ∀ [auto ring: CommutativeRing c] (a b: c): (a + b) * (a - b) = a * a - b * b := algebra
-- end ring-commutative

-- begin cases
theorem orComm ∀ (a b: Bool): (a ∨ b) = (b ∨ a) := cases

theorem andLeft ∀ (a b: Bool) (h: (a ∧ b) = True): a = True := cases

def clamp (lo hi x: Nat): Nat :=
  if x < lo then lo
  else if hi < x then hi
  else x

theorem clampBelow ∀ (lo hi x: Nat) (ordered: lo ≤ hi): clamp lo hi x ≤ hi := cases
-- end cases

-- begin cases-exists
theorem successorPositive ∀ (n: Nat) (h: ∃ (m: Nat) => n = m + 1): n > 0 := cases
-- end cases-exists

-- begin cases-constructors
theorem someSame ∀ (f: Nat → Nat) (x y: Nat) (h: Some x = Some y): f x = f y := cases
-- end cases-constructors

-- begin cases-parts
type Between (low n high: Nat): Prop = { above: low ≤ n, below: n ≤ high }

theorem betweenOf ∀ (low n high: Nat) (inside: (low <= n && n <= high) = True): Between low n high := cases

theorem modusPonens ∀ (a b c: Prop) (f: a → b → c) (x: a) (y: b): c := cases
-- end cases-parts

-- begin cases-iff
theorem andSwap ∀ (p q: Prop): p ∧ q ↔ q ∧ p := cases
-- end cases-iff

-- begin cases-once
def total: List Nat → Nat
  | [] => 0
  | [x, ..rest] => x + total rest

def dropLeadingZero: List Nat → List Nat
  | [0, ..rest] => rest
  | other => other

theorem dropKeepsTotal ∀ (xs: List Nat): total (dropLeadingZero xs) = total xs := cases

def isSpace: Char → Bool := matches
  | ' '
  | '\t'

theorem spaceIsSmall ∀ (c: Char) (space: isSpace c = True): c.toNat ≤ 32 := cases
-- end cases-once

-- begin cases-named
def bonus (lit: Bool) (n: Nat): Nat := if lit then n + 2 else n + 1

theorem bonusGrows ∀ (lit: Bool) (n: Nat): n < bonus lit n := cases lit then arithmetic

theorem smallSum ∀ (n: Nat) (h: n = 1 ∨ n = 2 ∨ n = 4): n + n ≤ 8 := cases h then arithmetic
-- end cases-named

-- begin facts
theorem chained ∀ (a b c d: Prop) (f: a → b) (g: b → c) (k: c → d) (x: a): d := byFacts

theorem applyToPart ∀ (a b c: Prop) (h: a ∧ b) (f: a → c): c ∧ b := byFacts

theorem lessTrans ∀ (a b c: Nat) (ab: a < b) (bc: b < c): a < c := arithmetic

theorem viaMiddle ∀ (x y z: Nat) (h: x < y ∧ y < z): x < z := byFacts [lessTrans]
-- end facts

-- begin spec
-- The specification: the plain recursive sum.
def sumTo: Nat → Nat
  | 0 => 0
  | Succ k => Succ k + sumTo k

-- The program: a loop with an accumulator.
def sumFast (n: Nat): Nat :=
  def loop: Nat → Nat → Nat
    | 0, total => total
    | Succ k, total => loop k (total + Succ k)
  loop n 0

-- What the loop computes, for any accumulator: the general statement is
-- what makes the induction go through.
theorem loopIsSum ∀ (n total: Nat): sumFast.loop n total = total + sumTo n := match n, total with
  | Zero, total => byComputing
  | Succ k, total => arithmetic [loopIsSum k (total + Succ k)]

theorem sumFastIsSum ∀ (n: Nat): sumFast n = sumTo n := loopIsSum n 0
-- end spec

-- begin induct
def countAbove (k: Nat): List Nat → Nat
  | [] => 0
  | [x, ..xs] => if k ≤ x then Succ (countAbove k xs) else countAbove k xs

theorem countAboveLe ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length := match induct (countAbove k xs) with
  | eq1 => arithmetic
  | eq2IfTrue y ys h ih => ih
  | eq2IfFalse y ys h ih => arithmetic

theorem skipsSmall ∀ (k x: Nat) (xs: List Nat) (h: (k <= x) = False): countAbove k [x, ..xs] = countAbove k xs :=
  countAbove.eq2.ifFalse k x xs h
-- end induct

-- begin induct-cases
theorem countAboveLeShared ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length := match induct (countAbove k xs) with
  | eq1 => arithmetic
  | eq2IfTrue y ys h ih | eq2IfFalse y ys h ih => arithmetic

type Pile = | Empty | More (weight: Nat) (rest: Pile)

def Pile.total: Pile → Nat
  | Empty => 0
  | More weight rest => weight + Pile.total rest

theorem totalAtLeastZero ∀ (pile: Pile): pile.total ≥ 0 := match induct pile.total with
  | eq1 => arithmetic
  | eq2 weight rest ih => arithmetic
-- end induct-cases

-- begin guard-eqs
def cap (limit: Nat): Nat → Nat
  | n if n <= limit => n
  | _ => limit

theorem capKeeps ∀ (limit n: Nat) (fits: n ≤ limit): cap limit n = n := cap.eq1 limit n fits

theorem capCuts ∀ (limit n: Nat) (over: (n <= limit) = False): cap limit n = limit := cap.eq2 limit n over

def skipThree: Nat → Nat
  | n if n != 3 => n
  | _ => 0

theorem skipThreeKeeps ∀ (n: Nat) (other: n ≠ 3): skipThree n = n := skipThree.eq1 n other

theorem skipThreeDrops: skipThree 3 = 0 := skipThree.eq2 3 byComputing
-- end guard-eqs

-- begin cases-guards
type TokenStart = | WordStart | DigitsStart | OtherStart

def tokenStart: List Char → Option TokenStart
  | [' ', .._] => None
  | [c, .._] if c.isAsciiLetter => Some WordStart
  | [c, .._] if c.isAsciiDigit => Some DigitsStart
  | [_, .._] => Some OtherStart
  | [] => None

theorem wordStartLetter ∀ (c: Char) (rest: List Char)
    (starts: tokenStart [c, ..rest] = Some WordStart):
    c.isAsciiLetter = True :=
  cases
-- end cases-guards

-- begin if-line-split
theorem zeroOrPositive ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then Inl h
  Inr arithmetic
-- end if-line-split

-- begin guard-refines
theorem capAtMost ∀ (limit n: Nat): cap limit n <= limit := match n with
  | n if n <= limit => arithmetic
  | _ => arithmetic
-- end guard-refines

-- begin guard-induct
def countBig: List Nat → Nat
  | [] => 0
  | [x, ..rest] if x > 3 => 1 + countBig rest
  | [_, ..rest] => countBig rest

theorem countBigAtMost ∀ (xs: List Nat): countBig xs ≤ xs.length := match induct (countBig xs) with
  | eq1 => arithmetic
  | eq2 x rest big ih => arithmetic
  | eq3 x rest small ih => arithmetic
-- end guard-induct

-- begin opaque
opaque def checksum (xs: List Nat): Nat := xs.foldLeft 0 (sum x => (sum * 31 + x) % 65521)

theorem checksumNil: checksum [] = 0 unfolding checksum := byComputing

test "checksum" := checksum [1, 2] == 33
-- end opaque

-- begin match-equation
def clampTo (limit n: Nat): Nat := if n ≤ limit then n else limit

theorem clampToAtMost ∀ (limit n: Nat): clampTo limit n ≤ limit := match fits: Nat.leq n limit with
  | True => fits
  | False => Nat.leRefl limit
-- end match-equation

-- begin match-lemma
theorem clampToFits ∀ (limit n: Nat): clampTo limit n ≤ limit ∧ clampTo limit n ≤ n := match fits: Nat.leq n limit with
  | True => Both (clampToAtMost limit n) (Nat.leRefl n)
  | False => Both (clampToAtMost limit n) arithmetic
-- end match-lemma

-- begin match-uncovered
def spare (n: Nat): Bool := 10 < n
def drop (n: Nat): Option Nat := if spare n then None else Some n
def kept (x: Option Nat): Bool := match x with
  | Some n => not (spare n)
  | None => True

theorem keptAfter ∀ (n: Nat): kept (drop n) = True := match spare n with
  | True => byComputing
  | False => byComputing
-- end match-uncovered

-- begin match-if
def step (xs: List Nat) (x: Nat): Nat := if seen: xs.contains x = True then 0 else 1

theorem stepLeOne ∀ (xs: List Nat) (x: Nat): step xs x ≤ 1 := match c: xs.contains x with
  | True => byComputing
  | False => byComputing
-- end match-if

-- begin decide
def firstOr (fallback: Nat) (xs: List Nat): Nat := if nonempty: 0 < xs.length then xs.headOr fallback else fallback

def safeAt (v: Vec Nat 3) (i: Nat): Option Nat := if inRange: i < 3 then Some (v.getLt i) else None
-- end decide

-- begin auto-term
def spaceLeft (used capacity: Nat) (room: used < capacity): Nat := capacity - used

def spaceAfterOne (used capacity: Nat) (room: used + 1 < capacity): Nat := spaceLeft (used + 1) capacity auto
-- end auto-term

-- begin bool-statement
def isSmall (n: Nat): Bool := n <= 3

theorem smallBoth ∀ (m n: Nat) (h: isSmall m ∧ isSmall n): isSmall n := h.right

theorem smallSame ∀ (n: Nat) (h: isSmall n): isSmall n = True := h
-- end bool-statement

-- begin readings
type Within (lo: Nat) (x: Nat) (hi: Nat): Prop = { low: lo ≤ x, high: x ≤ hi }

def within (lo x hi: Nat): Bool := lo <= x && x <= hi

@[reading]
theorem withinReads ∀ (lo x hi: Nat): within lo x hi ↔ Within lo x hi :=
  { forward = h => { low = h.left, high = h.right }, backward = r => Both r.low r.high }

theorem withinHigh ∀ (lo x hi: Nat) (h: within lo x hi): x ≤ hi := match h with | { low, high } => high

theorem withinLow ∀ (lo x hi: Nat) (h: within lo x hi): lo ≤ x := h.read.low

theorem withinSelf ∀ (x: Nat): within x x x := { low = Nat.leRefl x, high = Nat.leRefl x }

theorem eitherSide ∀ (a b: Bool) (h: (a || b) = True): b ∨ a := match h with
  | Inl ha => Inr ha
  | Inr hb => Inl hb
-- end readings

-- begin readings-decisions
theorem sameKey ∀ [auto eq: DecEq k] (a b c: k) (h: (a == b && b == c) = True): a = c := match h with
  | Both ab bc => rewrite ab.read, bc.read

theorem differ ∀ [auto eq: DecEq k] (a b: k) (h: (a == b) = False): a ≠ b := h.read
-- end readings-decisions

-- begin readings-auto
def small (x: Nat) [auto ok: x < 5]: Nat := x

def member (xs: List Nat) (y: Nat) (m: y ∈ xs) (h: xs.all (x => x < 5) = True): Nat := small y

theorem inRight ∀ (x: Nat) (xs: List Nat) (b: Bool) (h: (b && xs.contains x) = True): x ∈ xs := cases
-- end readings-auto

-- begin dependent
def pick (v: Vec Nat 3): Nat := v.get 2

theorem pickTrio: pick [1, 2, 3] = 3 := byComputing
-- end dependent

-- begin reify
theorem orElseIsGetOrElse ∀ (fallback: a) (t: () → {Fail} a):
    Fail.orElse fallback t = (Fail.toOption t).getOrElse fallback :=
  match reify t with
    | return x => byComputing
    | Fail.stop message, _ => byComputing
-- end reify

-- begin reify-helper
type Refusal = | NoToken | UnknownToken (token: Text)

def caller (token: Option Text): {Throw Refusal} Text :=
  let Some given := token else Throw.throw NoToken
  if given == "s3cret" then "ada" else Throw.throw (UnknownToken given)

--| Counts a visit by a known caller: the count afterwards, and the greeting
--| or the refusal.
def visit (count: Nat) (token: Option Text): (Nat, Result Text Refusal) := State.run count (() =>
  Throw.toResult (() =>
    let name := caller token
    State.modify (n => n + 1)
    "hello ${name}"))

theorem refusedVisitsDontCount ∀ (count: Nat) (token: Option Text) (refusal: Refusal)
    (refused: (visit count token).snd = Err refusal):
    (visit count token).fst = count :=
  match reify (() => caller token) with
    | return name => cases
    | Throw.raise thrown, _ => byComputing
-- end reify-helper

-- begin reify-law
theorem visitsCountAtMostOne ∀ (count: Nat) (token: Option Text): (visit count token).fst ≤ count + 1 :=
  rewrite Throw.isItsResult (() => caller token) then
    match Throw.toResult (() => caller token) with
      | Ok name => arithmetic
      | Err refusal => arithmetic
-- end reify-law

-- begin handler-law
ability Choose where
  oneOf: List Nat → {Choose} Nat

def answers (prog: () → {Choose} a): List a :=
  handle prog() with
    | return answer => [answer]
    | oneOf options, resume => options.flatMap resume

theorem answersEach ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.oneOf options)) = options.flatMap (option => answers (() => rest option)) :=
  byComputing
-- end handler-law

-- begin law-per-call
--| Takes `wanted` from the stock, one box at a time: how many there were.
def take: (wanted: Nat) → {State Nat} Nat
  | 0 => 0
  | Succ wanted =>
    match State.get () with
      | 0 => 0
      | Succ left =>
        State.put left
        take wanted + 1

def order (first second: Nat): {State Nat} Nat :=
  let big := take first
  let small := take second
  big + small

theorem takeKeepsCount ∀ (stock wanted: Nat):
    (State.run stock (() => take wanted)).fst + (State.run stock (() => take wanted)).snd = stock :=
  match wanted, stock with
    | 0, _ => byComputing
    | Succ _, 0 => byComputing
    | Succ wanted, Succ left =>
      rewrite State.runThen (() => take wanted) (taken => taken + 1) left then arithmetic [takeKeepsCount left wanted]

theorem orderKeepsCount ∀ (stock first second: Nat):
    (State.run stock (() => order first second)).fst + (State.run stock (() => order first second)).snd = stock :=
  let big := takeKeepsCount stock first
  let small := takeKeepsCount (State.run stock (() => take first)).fst second
  rewrite State.runThen (() => take first) _ stock, State.runThen (() => take second) _ _ then arithmetic
-- end law-per-call

-- begin walk
def nextNumber(): {Parse Nat} Option Nat := Parse.next (n => True)

@[walk]
theorem givesNextNumber: Parse.Gives Parse.Invariant.any (() => nextNumber()) ((seen: Option Nat) => True) :=
  Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)

def capped (limit: Nat): {Parse Nat} Nat := match nextNumber() with
  | Some n => if n <= limit then n else limit
  | None => 0

theorem givesCapped ∀ (limit: Nat): Parse.Gives Parse.Invariant.any (() => capped limit) (n => n <= limit) :=
  byWalking []
-- end walk

-- begin funext
theorem doubleIsTimesTwo: double = (n => 2 * n) := Quot.funext Nat (n => Nat) double (n => 2 * n) twiceIsDouble
-- end funext

-- begin ext
theorem doubleIsTimesTwoExt: double = (n => 2 * n) := Function.ext twiceIsDouble

theorem addAfterAdd: (n => n + 1) ∘ (n => n + 2) = (n => n + 3) := Function.ext (n => byComputing)
-- end ext

-- begin export
export def clampPercent (n: Nat): Nat := clampTo 100 n

theorem clampPercentAtMost ∀ (n: Nat): clampPercent n ≤ 100 := clampToAtMost 100 n
-- end export

test "the program agrees with the specification on an example" := sumFast 100 == 5050 ∧ sumTo 100 == 5050

-- begin logic
theorem headIn ∀ (x: Nat) (rest: List Nat): x ∈ [x, ..rest] := Inl byComputing

theorem notInEmpty ∀ (x: Nat): x ∉ [] := none => none

theorem bothWays ∀ (p q: Prop): p ∧ q ↔ q ∧ p :=
  { forward = h => Both h.right h.left, backward = h => Both h.right h.left }

theorem hasSquareRoot: ∃ (n: Nat) => n * n = 49 := Witness 7 byComputing

def unseen (seen xs: List Nat): List Nat := xs.filter (x => x ∉ seen)
-- end logic

-- begin tuples
theorem squareRoot: ∃ (n: Nat) => n > 2 ∧ n * n = 49 := (7, byDecision, byComputing)

theorem rootOf ∀ (h: ∃ (n: Nat) => n > 2 ∧ n * n = 49): ∃ (m: Nat) => m * m = 49 :=
  let (n, _, square) := h
  (n, square)

theorem swapAnd ∀ (p q: Prop): p ∧ q → q ∧ p
  | (a, b) => (b, a)

theorem secondOf ∀ (p q: Prop) (h: p ∧ q): q := h.right
-- end tuples

-- begin let-else-proof
theorem someOrNone ∀ (o: Option Nat): o = None ∨ (∃ (x: Nat) => o = Some x) :=
  let Some x := o else Inl byComputing
  Inr (x, byComputing)
-- end let-else-proof

-- begin forall
theorem zeroPlusAll ∀ (n: Nat): 0 + n = n := byComputing

theorem atOneAndTwo ∀ (p: Nat -> Prop) (all: ∀ (n: Nat) => p n): p 1 ∧ p 2 := Both (all 1) (all 2)

theorem swapSum ∀ (comm: ∀ (a b: Nat) => a + b = b + a): 2 + 5 = 5 + 2 := comm 2 5
-- end forall

-- begin bounded
def Highest (adapters: List Nat) (highest: Nat): Prop := highest ∈ adapters ∧ (∀ (x ∈ adapters) => x ≤ highest)

theorem belowTop ∀ (n: Nat): ∀ (i ∈ 0 ..< n) => i < n := i inRange => arithmetic

theorem bigOne: ∃ (n ∈ [4, 9]) => n ≥ 5 := (9, Inr (Inl byComputing), arithmetic)

def CloseTogether (readings: List Nat): Prop := ∀ (low high ∈ readings) => low ≤ high → high - low ≤ 10
-- end bounded

-- begin subset
theorem stillAllowed ∀ (asked allowed more: List Nat) (sub: asked ⊆ allowed) (grows: allowed ⊆ more): asked ⊆ more :=
  x member => grows x (sub x member)

def refused (allowed: List Nat) (requests: List (List Nat)): List (List Nat) :=
  requests.filter (asked => ¬(asked ⊆ allowed))

test "refused" := refused [1, 2, 3] [[1], [2, 5], [3, 1]] == [[2, 5]]
-- end subset

-- begin setops
theorem insideBoth ∀ (a b: Set Nat): a ∩ b ⊆ a ∪ b :=
  Set.subsetTrans (a ∩ b) a (a ∪ b) (Set.intersectSubsetLeft a b) (Set.subsetUnionLeft a b)

theorem unionGrows ∀ (a b c: Set Nat) (ab: a ⊆ b): a ∪ c ⊆ b ∪ c :=
  Set.unionSubset a c (b ∪ c) (Set.subsetTrans a b (b ∪ c) ab (Set.subsetUnionLeft b c)) (Set.subsetUnionRight b c)
-- end setops

test "unseen" := unseen [1, 2] [1, 2, 3] == [3]

-- begin literal-arms
type Keyword = | Def | Theorem

-- Written as arms: the proofs below use its equations, `keyword.eq3`.
def keyword (word: Text): Option Keyword := match word with
  | "def" => Some Def
  | "theorem" => Some Theorem
  | _ => None

theorem keywordOther ∀ (word: Text) (notDef: word ≠ "def") (notTheorem: word ≠ "theorem"): keyword word = None :=
  keyword.eq3 word notDef notTheorem

theorem onlyDef ∀ (word: Text) (h: keyword word = Some Def): word = "def" :=
  if isDef: word = "def" then isDef
  else if isTheorem: word = "theorem" then (rewrite isTheorem at h then match Option.someInjective h with | ())
  else (rewrite keywordOther word isDef isTheorem at h then match h with | ())
-- end literal-arms

-- begin catch-all-facts
theorem otherWord ∀ (word: Text): keyword word = None ∨ word = "def" ∨ word = "theorem" := match word with
  | "def" => Inr (Inl byComputing)
  | "theorem" => Inr (Inr byComputing)
  | other => Inl (keyword.eq3 other byDecision byDecision)
-- end catch-all-facts

-- begin or-pattern-proof
theorem keywordLength ∀ (word: Text) (known: word = "def" ∨ word = "let"): word.length = 3 := match known with
  | Inl same | Inr same => rewrite same
-- end or-pattern-proof

-- begin time
def countdown: Nat → List Nat
  | 0 => []
  | Succ k => [Succ k, ..countdown k]

theorem countdownTime ∀ (n: Nat): countdown.time n = n + 1 := match n with
  | 0 => byComputing
  | Succ k => arithmetic [countdownTime k]
-- end time

-- begin time-higher-order
def applyTwice (f: Nat → Nat) (n: Nat): Nat := f (f n)

theorem applyTwiceTime ∀ (f fTime: Nat → Nat) (n: Nat): applyTwice.time f n fTime = fTime n + fTime (f n) + 1 :=
  byComputing
-- end time-higher-order

-- begin time-local
def weighted (weight: Nat) (xs: List Nat): Nat :=
  def go (total: Nat): (rest: List Nat) → Nat
    | [] => total
    | [x, ..rest] => go (total + x * weight) rest
  go 0 xs

theorem goTime ∀ (weight total: Nat) (rest: List Nat): weighted.go.time weight total rest = 3 * rest.length + 1 :=
  match rest with
    | [] => byComputing
    | [x, ..rest] => arithmetic [goTime weight (total + x * weight) rest]

theorem weightedTime ∀ (weight: Nat) (xs: List Nat): weighted.time weight xs = 3 * xs.length + 2 :=
  arithmetic [goTime weight 0 xs]
-- end time-local

-- begin time-bound
def sumAll: (xs: List Nat) → Nat
  | [] => 0
  | [x, ..rest] => x + sumAll rest

theorem sumAllTime ∀ (xs: List Nat): sumAll.time xs = 2 * xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [sumAllTime rest]

theorem sumAllLinear: sumAll.time ∈ O (n) where n := xs.length := Cost.ofLe _ _ 2 1 (xs => arithmetic [sumAllTime xs])
-- end time-bound

-- begin time-bound-auto
def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctTime ∀ [auto ord: Ord k] (xs: List k) (compareTime: k → k → Nat):
    distinct.time xs compareTime ≤ Set.fromList.time xs compareTime + 9 :=
  arithmetic

theorem distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ c :=
  compareTime cheap =>
    Cost.mono _ _ _ (Cost.add _ _ _ (Set.fromListTimeBound c compareTime cheap) (Cost.const _ 9)) (xs =>
      distinctTime xs compareTime)

theorem distinctNatBound: Cost.O ((xs: List Nat) => xs.length * Nat.log2 xs.length) (xs =>
      distinct.time xs Nat.compare.time) :=
  distinctBound 3 Nat.compare.time Nat.compareTimeAtMost
-- end time-bound-auto

-- begin method-cost
type Spot = { x: Int, y: Int }

theorem Spot.compareCostAtMost ∀ (a b: Spot): Ord.compare.cost a b ≤ 11 :=
  arithmetic [
    Int.compareTimeAtMost a.x b.x,
    Int.compareTimeAtMost a.y b.y,
    Std.Ordering.andThenTimeIs (a.x.compare b.x) (a.y.compare b.y)
  ]

theorem Spot.lookupAtMost ∀ (spots: Set Spot) (at: Spot):
    Set.contains.time spots at Ord.compare.cost ≤ (3 * Nat.log2 (spots.size + 1) + 3) * 13 + 7 :=
  Set.containsTimeAtMost spots at _ 11 (other => Spot.compareCostAtMost at other)
-- end method-cost

-- begin read-back
type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem Span.readBack ∀ (span: Span): Span.read span.low span.high = Some span := cases

theorem Span.readValid ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = Some { low, high, ok } := rewrite ok
-- end read-back

-- begin induct-if
def entryAt (xs: List Nat) (position: Nat): Nat
    decreasing position
:=
  if inside: position < xs.length then xs.getLt position
  else if position = 0 then 0
  else entryAt xs (position - 1)

theorem entryAtInside ∀ (xs: List Nat) (position: Nat)
    (inside: position < xs.length):
    Some (entryAt xs position) = xs.get position :=
  match induct (entryAt xs position) with
    | eqIfTrue index fits => (List.getLtGet xs index fits).flipped
    | eqIfFalseIfTrue _ fits _ => Void.impossible (fits inside)
    | eqIfFalseIfFalse _ fits _ _ => Void.impossible (fits inside)
-- end induct-if

-- begin relation
def Next (low high: Nat): Prop := high = low + 1

-- A way from one number to another, of one step or more.
type Reaches (edge: Nat → Nat → Prop): (from to: Nat) → Prop =
  | Directly (from to: Nat) (step: edge from to): Reaches edge from to
  | Through (from middle to: Nat) (step: edge from middle) (more: Reaches edge middle to): Reaches edge from to

theorem twoSteps: Reaches Next 0 2 := Through 0 1 2 byComputing (Directly 1 2 byComputing)
-- end relation

-- begin relation-cases
theorem goesUp ∀ [low high: Nat] (way: Reaches Next low high): low < high := match way with
  | Directly _ _ step => rewrite step then arithmetic
  | Through _ _ _ step more =>
    let beyond := goesUp more
    rewrite step at beyond then arithmetic
-- end relation-cases

-- begin reads-back
def pageRange(): {Parse Char} (Nat, Nat) :=
  let first := Parse.nat()
  Parse.char '-'
  let last := Parse.nat()
  (first, last)

def written (first last: Nat): List Char := first.toText.toList ++ ['-', ..last.toText.toList]

theorem pageRangeRuns ∀ (first last: Nat) (rest: List Char)
    (stops: rest.takeWhile Parse.isDigit = []):
    Parse.Runs pageRange (written first last) rest (first, last) :=
  rewrite List.appendAssoc first.toText.toList ['-', ..last.toText.toList] rest then
    Parse.runsOnThen
      (Parse.runsNatText first _ byComputing)
      (Parse.runsOnThen
        (Parse.runsChar '-' _)
        (Parse.runsOnMap (last => (first, last)) (Parse.runsNatText last rest stops)))

theorem pageRangeReadsBack ∀ (first last: Nat): Parse.run (written first last) pageRange = Ok (first, last) :=
  Parse.runsRun _ _ _ (pageRangeRuns first last [] byComputing)
-- end reads-back

-- begin lexer-reads-back
def side(): {Parse (Parse.Located Nat)} Nat := Parse.one "a number" (token => Some token.value)

def size(): {Parse (Parse.Located Nat)} (Nat, Nat) :=
  let width := side()
  let height := side()
  (width, height)

def readSize (input: Text): {Fail} (Nat, Nat) := Parse.tokens input (() => Parse.lexer Parse.spaces Parse.nat) size

def sizeText (width height: Nat): Text := "${width} ${height}"

theorem numberNotSpace ∀ (number: Nat) (rest: List Char): (number.toText.toList ++ rest).takeWhile Parse.isSpace = [] :=
  let digits := Nat.toTextAllDigits number
  let some := Nat.toTextNotEmpty number
  match written: number.toText.toList with
    | [] => cases
    | [digit, ..more] =>
      let isDigit: digit.isAsciiDigit := cases
      let notSpace: Parse.isSpace digit = False := byFacts
      rewrite notSpace

theorem sizeReadsBack ∀ (width height: Nat):
    Fail.toResult (() => readSize (sizeText width height)) = Ok (width, height) :=
  Parse.runsTokensLexer
    (sizeText width height)
    Parse.spaces
    Parse.nat
    size
    []
    [(width.toText.toList, [' '], width), (height.toText.toList, [], height)]
    (width, height)
    (rewrite List.appendNil height.toText.toList)
    (Parse.runsSpaces [] _ byComputing (numberNotSpace width _))
    (
      Nat.toTextNotEmpty width,
      Parse.runsNatText width _ byComputing,
      Parse.runsSpaces [' '] _ byComputing (numberNotSpace height _),
      Nat.toTextNotEmpty height,
      Parse.runsNatText height _ byComputing,
      Parse.runsSpaces [] _ byComputing byComputing,
      Parse.declinesNat [] byComputing
    )
    (Parse.runsOnThen
      (Parse.runsOne "a number" _ _ width _ byComputing)
      (Parse.runsOnMap (height => (width, height)) (Parse.runsOne "a number" _ _ height [] byComputing)))
-- end lexer-reads-back
