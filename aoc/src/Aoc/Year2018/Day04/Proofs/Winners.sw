--| What `Map.maxKeysBy`'s winners say, for both parts: a lone winner beats
--| every other key, two tied winners leave no key that beats all the
--| others, and a map with any entry has a winner. Stated for any map whose
--| entries score a `Nat`; candidates for std beside `Map.memMaxKeysBy`.

namespace Aoc.Year2018.Day04.Proofs
import Std (Eq, List, Map, Nat, Option, Pair)

--| `score` gives each key of `m` the result of `f` on its entry, and 0 to a
--| key `m` lacks.
def Scores [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (score: k → Nat): Prop :=
  (∀ (key: k) (value: v) => m.get key = Some value → score key = f key value)
    ∧ (∀ (key: k) => m.get key = None → score key = 0)

--| Filtering a list keeps its images distinct.
theorem distinctMapFilter ∀ (xs: List a) (p: a → Bool) (f: a → b)
    (distinct: List.Distinct (xs.map f)):
    List.Distinct ((xs.filter p).map f) :=
  match xs, distinct with
    | [], _ => Trivial
    | [x, ..rest], Both notLater restDistinct =>
      let kept := distinctMapFilter rest p f restDistinct
      match keep: p x with
        | True =>
          let fromRest := (y: a) (inFiltered: y ∈ rest.filter p) => (List.memFilter rest p inFiltered).left
          Both (later => notLater (List.memMapOfSub f (rest.filter p) rest fromRest (f x) later)) kept
        | False => kept

--| No key wins twice.
theorem maxKeysByDistinct ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b):
    List.Distinct (m.maxKeysBy f) :=
  rewrite Map.maxKeysByToList m f then
    match found: m.toList.maxBy (e => f e.fst e.snd) with
      | None => Trivial
      | Some best => distinctMapFilter m.toList _ Pair.fst (Map.keysDistinct m)

--| A winner scores at least as much as any key.
theorem winnerAtLeast ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (score: k → Nat)
    (scores: Scores m f score) (winner: k)
    (won: winner ∈ m.maxKeysBy f) (other: k):
    score other ≤ score winner :=
  let (value, there, most) := (Map.memMaxKeysBy m f winner).forward won
  rewrite scores.left winner value there then
    match theirs: m.get other with
      | None => rewrite scores.right other theirs then arithmetic
      | Some otherValue => rewrite scores.left other otherValue theirs then most other otherValue theirs

--| A lone winner that scores anything beats every other key.
theorem onlyWinnerBeats ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (score: k → Nat)
    (scores: Scores m f score) (winner: k)
    (won: m.maxKeysBy f = [winner])
    (positive: 0 < score winner) (other: k)
    (differs: other ≠ winner):
    score other < score winner :=
  let (value, there, most) := (Map.memMaxKeysBy m f winner).forward (rewrite won then Inl byComputing)
  match theirs: m.get other with
    | None => rewrite scores.right other theirs then positive
    | Some otherValue =>
      rewrite scores.left other otherValue theirs, scores.left winner value there then
        if beaten: f other otherValue < f winner value then beaten
        else
          let atLeast: f winner value ≤ f other otherValue := arithmetic
          let alsoWins: other ∈ m.maxKeysBy f := (Map.memMaxKeysBy m f other).backward (
            otherValue,
            theirs,
            (key keyValue present => Nat.leTrans _ _ _ (most key keyValue present) atLeast)
          )
          rewrite won at alsoWins then
            match alsoWins with
              | Inl same => (differs same.flipped).impossible
              | Inr never => never.impossible

--| With two winners tied, no key beats every other.
theorem tiedNoneBeats ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (score: k → Nat)
    (scores: Scores m f score)
    (first second: k) (rest: List k)
    (tied: m.maxKeysBy f = [first, second, ..rest]) (best: k)
    (beatsAll: ∀ (other: k) => other ≠ best → score other < score best):
    Void :=
  let distinct := maxKeysByDistinct m f
  rewrite tied at distinct then
    let (Both notLater _) := distinct
    let differ: first ≠ second := same => notLater (Inl same.flipped)
    let firstAtLeast := winnerAtLeast m f score scores first (rewrite tied then Inl byComputing) best
    let secondAtLeast := winnerAtLeast m f score scores second (rewrite tied then Inr (Inl byComputing)) best
    match same: second == best with
      | True =>
        let beaten := beatsAll first (isBest => differ (Eq.trans isBest same.read.flipped))
        arithmetic
      | False =>
        let beaten := beatsAll second same.read
        arithmetic

--| A map with an entry has a winner.
theorem hasWinner ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (key: k) (value: v)
    (there: m.get key = Some value):
    ∃ (winner: k) => winner ∈ m.maxKeysBy f :=
  match found: m.maxBy f with
    | None => (Map.maxByNotNone m f key value there found).impossible
    | Some (best, bestValue) =>
      let (bestThere, most) := Map.maxBySome m f best bestValue found
      (best, (Map.memMaxKeysBy m f best).backward (bestValue, bestThere, most))

--| A map with an entry has winners.
theorem someWinner ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (key: k) (value: v)
    (there: m.get key = Some value)
    (none: m.maxKeysBy f = []):
    Void :=
  let (winner, wins) := hasWinner m f key value there
  rewrite none at wins then wins

--| A key that beats every other key is a winner, so it is the lone winner.
theorem beaterIsWinner ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (score: k → Nat)
    (scores: Scores m f score) (winner: k)
    (won: m.maxKeysBy f = [winner]) (best: k)
    (beatsAll: ∀ (other: k) => other ≠ best → score other < score best):
    best = winner :=
  match same: best == winner with
    | True => same.read
    | False =>
      let atLeast := winnerAtLeast m f score scores winner (rewrite won then Inl byComputing) best
      let beaten := beatsAll winner (isBest => same.read isBest.flipped)
      let impossible: Void := arithmetic
      impossible.impossible

--| A map with a key scoring anything has winners.
theorem positiveWins ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (score: k → Nat)
    (scores: Scores m f score) (key: k)
    (positive: 0 < score key)
    (none: m.maxKeysBy f = []):
    Void :=
  match there: m.get key with
    | Some value => someWinner m f key value there none
    | None =>
      let zero := scores.right key there
      arithmetic
