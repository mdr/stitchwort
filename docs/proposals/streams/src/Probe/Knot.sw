namespace Probe.Knot

import Std (Char, Decidable, List, Nat, ProofBox, Stream, Eq, Quot, Text, Void)

-- SW-6464 (docs/proposals/knot-streams.md): a stream defined in terms of
-- its own earlier values, with no kernel change.

-- The value at `p`, for any `fuel` above `p`: the rule may read positions
-- below `p`, and each read has less fuel.
def earlierFuel (rule: (p: Nat) → ((q: Nat) → q < p → a) → a) (fuel p: Nat) (h: p < fuel): a := match fuel with
  | Succ k => rule p (q below => earlierFuel rule k q (arithmetic [below, h]))

def earlierAt (rule: (p: Nat) → ((q: Nat) → q < p → a) → a) (p: Nat): a := earlierFuel rule (Succ p) p (arithmetic [])

--| The stream whose value at each position is `rule` of that position and
--| a reader of the earlier values: `earlier q proof` is the value at `q`,
--| given a proof that `q` is before the position being defined.
@[noReceiver]
def fromEarlier (rule: (p: Nat) → ((q: Nat) → q < p → a) → a): Stream a := Stream.fromFn (earlierAt rule)

-- Fibonacci, reading its own two earlier values.
def fibs: Stream Nat := fromEarlier (p earlier =>
  if small: p < 2 then p else earlier (p - 1) (arithmetic [small]) + earlier (p - 2) (arithmetic [small]))

test "fibs" := fibs.take 8 == [0, 1, 1, 2, 3, 5, 8, 13]

-- AoC 2026 day 8: part n copies n letters starting at letter n, reversed.
-- The letter at `position` past the seed is a copy of the letter at
-- `sourceOf`, which is earlier when the seed has two letters or more.
type Seed = { letters: List Char, long: 2 ≤ letters.length }

def partsBefore (offset: Nat): Nat := (Nat.sqrt (8 * offset + 1) - 1) / 2

theorem halfRootFits ∀ (offset root parts: Nat)
    (below: root * root ≤ 8 * offset + 1)
    (halved: parts * 2 ≤ root - 1):
    parts * parts + parts ≤ 2 * offset :=
  if some: 1 ≤ root then
    let squared := Nat.squareMono (2 * parts + 1) root (arithmetic [halved, some])
    let expanded: (2 * parts + 1) * (2 * parts + 1) = 4 * (parts * parts) + 4 * parts + 1 := algebra []
    arithmetic [squared, expanded, below]
  else
    let none: parts = 0 := arithmetic [halved, some]
    rewrite none then arithmetic []

theorem partsBeforeFit ∀ (offset: Nat): partsBefore offset * partsBefore offset + partsBefore offset ≤ 2 * offset :=
  halfRootFits offset
    (Nat.sqrt (8 * offset + 1))
    (partsBefore offset)
    (Nat.sqrtSquareLe (8 * offset + 1))
    (Nat.divMulLe (Nat.sqrt (8 * offset + 1) - 1) 2)

theorem threeBelowSquare ∀ (k: Nat): 3 * k ≤ k * k + 2 :=
  if big: 3 ≤ k then arithmetic [Nat.leMulRight 3 k k big]
  else if two: 2 ≤ k then arithmetic [Nat.leMulRight 2 k k two, big]
  else if one: 1 ≤ k then arithmetic [Nat.leMulRight 1 k k one, two]
  else arithmetic [one]

def sourceOf (seedLength position: Nat): Nat :=
  let offset := position - seedLength
  let before := partsBefore offset
  2 * before - (offset - before * (before + 1) / 2)

theorem sourceBelow ∀ (seedLength position: Nat)
    (long: 2 ≤ seedLength)
    (outside: seedLength ≤ position):
    sourceOf seedLength position < position :=
  let offset := position - seedLength
  let before := partsBefore offset
  let fit := partsBeforeFit offset
  let three := threeBelowSquare before
  let below: 2 * before - (offset - before * (before + 1) / 2) < position := arithmetic [fit, three, long, outside]
  below

-- The knot: each letter past the seed is read from the stream itself.
def Seed.stream (seed: Seed): Stream Char := fromEarlier (position earlier =>
  if inside: position < seed.letters.length then seed.letters.getLt position
  else
    earlier
      (sourceOf seed.letters.length position)
      (sourceBelow seed.letters.length position seed.long (arithmetic [inside])))

def ab: Seed := { letters = ['a', 'b'], long = byComputing }

test "day 8 start" := Text.fromList (ab.stream.take 12) == "abaabbaaabba"

test "day 8 far" := ab.stream.at 100000000000000 == 'a'

-- The same letters built the slow way, as day 8's part 1 does: a list
-- extended one part at a time.
def grown (letters: List Char) (step parts: Nat): List Char := match parts with
  | Zero => letters
  | Succ k => grown (letters ++ (letters.drop (step - 1) |> .take step |> .reverse)) (step + 1) k

test "day 8 agrees with the list" := ab.stream.take 300 == (grown ab.letters (step := 1) (parts := 30)).take 300

-- Two functions of a proof with the same results are equal: `Quot.funext`
-- takes a domain of data, so the proof is boxed for it and unboxed after.
theorem funextBoxed ∀ (p: Prop) (a: Type) (u v: ProofBox p → a)
    (same: u = v):
    ((x: p) => u { proof = x }) = ((x: p) => v { proof = x }) :=
  Eq.cong [b := p → a] (k => ((x: p) => k { proof = x })) same

theorem funextProof ∀ (p: Prop) (a: Type) (f g: p → a) (h: ∀ (x: p) => f x = g x): f = g :=
  funextBoxed p a
    (b => f b.proof)
    (b => g b.proof)
    (Quot.funext (ProofBox p) (b => a) (b => f b.proof) (b => g b.proof) (b => h b.proof))

-- The fuel doesn't matter.
theorem earlierFuelSame ∀ (rule: (p: Nat) → ((q: Nat) → q < p → a) → a) (k j p: Nat)
    (h: p < k)
    (i: p < j):
    earlierFuel rule k p h = earlierFuel rule j p i :=
  match k, j with
    | Succ k', Succ j' =>
      Eq.cong
        (e => rule p e)
        (Quot.funext Nat (q => q < p → a) _ _ (q =>
          funextProof (q < p) a _ _ (below =>
            earlierFuelSame rule k' j' q (arithmetic [below, h]) (arithmetic [below, i]))))

--| The defining equation: the value at `p` is the rule's, reading the
--| stream's own earlier values.
theorem fromEarlierAt ∀ (rule: (p: Nat) → ((q: Nat) → q < p → a) → a) (p: Nat):
    (fromEarlier rule).at p = rule p (q below => (fromEarlier rule).at q) :=
  Eq.cong
    (e => rule p e)
    (Quot.funext Nat (q => q < p → a) _ _ (q =>
      funextProof (q < p) a _ _ (below => earlierFuelSame rule p (Succ q) q below (arithmetic []))))

--| The knot: the stream `f` gives when handed the stream itself. While the
--| value at `p` is worked out, `f`'s argument holds the stream's own values
--| before `p`, and `start` from `p` on. Always defined; it is a fixed point
--| of `f` when `f` reads only earlier values ([`fixIs`]).
def fix (start: a) (f: Stream a → Stream a): Stream a :=
  fromEarlier (p earlier => (f (Stream.fromFn (q => if below: q < p then earlier q below else start))).at p)

--| `f`'s result at each position depends only on its argument's earlier
--| values: what makes `s = f s` a definition of `s`.
def ReadsEarlier (f: Stream a → Stream a): Prop :=
  ∀ (s t: Stream a) (p: Nat) => (∀ (q: Nat) => q < p → s.at q = t.at q) → (f s).at p = (f t).at p

--| The knot equation, as an equality of streams.
theorem fixIs ∀ (start: a) (f: Stream a → Stream a) (causal: ReadsEarlier f): fix start f = f (fix start f) :=
  Stream.ext (fix start f) (f (fix start f)) (p =>
    (fromEarlierAt
      (p' earlier => (f (Stream.fromFn (q => if below: q < p' then earlier q below else start))).at p')
      p).trans
      (causal (Stream.fromFn (q => if below: q < p then (fix start f).at q else start)) (fix start f) p (q below =>
        Decidable.elimEq _ _ _ ((fix start f).at q) (yes => byComputing) (no => Void.impossible (no below)))))

-- Haskell's `fibs = 0 : 1 : zipWith (+) fibs (tail fibs)`.
def fibStep (s: Stream Nat): Stream Nat := Stream.cons 0 (Stream.cons 1 (s.zipWith s.tail (x y => x + y)))

theorem fibStepReadsEarlier: ReadsEarlier fibStep := s t p same =>
  match p with
    | Zero => byComputing
    | Succ Zero => byComputing
    | Succ (Succ k) =>
      rewrite Stream.zipWithAt s s.tail (x y => x + y) k,
          Stream.zipWithAt t t.tail (x y => x + y) k,
          Stream.tailAt s k,
          Stream.tailAt t k,
          same k (arithmetic []),
          same (Succ k) (arithmetic [])

def fibsKnot: Stream Nat := fix 0 fibStep

theorem fibsKnotIs: fibsKnot = Stream.cons 0 (Stream.cons 1 (fibsKnot.zipWith fibsKnot.tail (x y => x + y))) :=
  fixIs 0 fibStep fibStepReadsEarlier

test "fibs knot" := fibsKnot.take 8 == [0, 1, 1, 2, 3, 5, 8, 13]

--| A fixed point of an `f` that reads only earlier values is the knot:
--| `s = f s` has one solution.
theorem fixUniqueBelow ∀ (start: a) (f: Stream a → Stream a)
    (causal: ReadsEarlier f) (s: Stream a)
    (same: s = f s) (n p: Nat)
    (below: p < n):
    s.at p = (fix start f).at p :=
  match n with
    | Succ k =>
      calc s.at p
        _ = (f s).at p := Eq.cong (.at p) same
        _ = (f (fix start f)).at p :=
          causal s (fix start f) p (q earlier => fixUniqueBelow start f causal s same k q (arithmetic [earlier, below]))
        _ = (fix start f).at p := Eq.cong (.at p) (fixIs start f causal).flipped

theorem fixUnique ∀ (start: a) (f: Stream a → Stream a)
    (causal: ReadsEarlier f) (s: Stream a)
    (same: s = f s):
    s = fix start f :=
  Stream.ext s (fix start f) (p => fixUniqueBelow start f causal s same (Succ p) p (arithmetic []))

-- Day 8's knot as Haskell writes it,
--   s = seed ++ concat [reverse (take n (drop (n - 1) s)) | n <- [1 ..]]
-- as a function of the stream `s`. `prepend` and `joined` are what std
-- would need for it.

--| The letters of `xs`, then the stream.
def prepend (xs: List a) (s: Stream a): Stream a :=
  Stream.fromFn (p => if inside: p < xs.length then xs.getLt p else s.at (p - xs.length))

-- Position `p` of parts `n`, `n + 1`, … joined end to end. A part with no
-- values ends the search: `none` stands for everything after it.
def joinedAt (none: a) (parts: Nat → List a) (n p: Nat): a
    decreasing p
:=
  match parts n with
    | [] => none
    | [x, ..rest] =>
      if inside: p < Succ rest.length then [x, ..rest].getOr p none
      else joinedAt none parts (n + 1) (p - Succ rest.length)

def joined (none: a) (parts: Nat → List a): Stream a := Stream.fromFn (joinedAt none parts 0)

def dayStep (seed: List Char) (s: Stream Char): Stream Char :=
  prepend seed (joined '?' (n => (s.drop n).take (n + 1) |> .reverse))

def knotted (seed: List Char): Stream Char := fix '?' (dayStep seed)

test "day 8 as the knot" := knotted ab.letters |> .take 40 == ab.stream.take 40

-- With one letter part 2 reads its own letter 3 (Haskell: `<<loop>>`).
-- Here the stream is still defined, and that read gives `?`.
test "one letter" := Text.fromList ((knotted ['a']).take 6) == "aa?a?a"
