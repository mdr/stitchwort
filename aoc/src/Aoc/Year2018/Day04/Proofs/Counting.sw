--| How often a minute, or a guard and a minute, turns up among the naps'
--| minutes: the counts both parts take their maximum over.

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Bag, Bool, Eq, List, Map, Nat, NonEmptyList, Option)

--| A nap lasts as many minutes as it has.
theorem napLength ∀ (nap: Nap): nap.length = nap.awake.value - nap.asleep.value :=
  rewrite List.lengthMap (nap.asleep.value ..< nap.awake.value) Minute then
    List.lengthRange nap.asleep.value nap.awake.value

--| A nap includes a minute once if it falls between its ends, and otherwise
--| not at all.
theorem napMinutesCount ∀ (nap: Nap) (minute: Minute):
    nap.minutes.count (== minute) = Bool.toNat (nap.asleep ≤ minute && minute < nap.awake) :=
  rewrite List.countMap (nap.asleep.value ..< nap.awake.value) (== minute) Minute then
    List.countRangeBetweenEq nap.asleep.value nap.awake.value minute.value

--| A nap's (guard, minute) pairs include a given pair once if the nap is
--| that guard's and includes that minute, and otherwise not at all.
theorem napPairsCount ∀ (nap: Nap) (guard: GuardId) (minute: Minute):
    (nap.minutes.map (asleepAt => (nap.guard, asleepAt))).count (== (guard, minute))
      = Bool.toNat (nap.guard == guard && nap.asleep ≤ minute && minute < nap.awake) :=
  rewrite List.countMap nap.minutes (== (guard, minute)) (asleepAt => (nap.guard, asleepAt)) then
    match same: nap.guard == guard with
      | True => napMinutesCount nap minute
      | False => List.countFalse nap.minutes

--| Each (guard, minute) pair turns up in part 2's list as often as the
--| guard was asleep at that minute.
theorem pairsCount ∀ (naps: List Nap) (guard: GuardId) (minute: Minute):
    [for nap in naps, asleepAt in nap.minutes => (nap.guard, asleepAt)].count (== (guard, minute))
      = timesAsleep naps guard minute :=
  rewrite List.countFlatMap (nap => nap.minutes.map (asleepAt => (nap.guard, asleepAt))) (== (guard, minute)) naps,
      List.sumByCong naps _ _ (nap => napPairsCount nap guard minute),
      <- List.countSumBy naps (nap => nap.guard == guard && nap.asleep ≤ minute && minute < nap.awake)

--| A nap that lasts at least a minute has its guard asleep at its first
--| minute.
theorem sleptAtStart ∀ (naps: List Nap) (nap: Nap)
    (inNaps: nap ∈ naps)
    (slept: nap.asleep < nap.awake):
    0 < timesAsleep naps nap.guard nap.asleep :=
  List.countPositive naps _ nap inNaps arithmetic

--| A guard's group of naps, or none, is the guard's naps.
theorem groupNaps ∀ (naps: List Nap) (guard: GuardId):
    NonEmptyList.orEmpty (Map.get (Map.groupBy naps .guard) guard) = naps.filter (nap => nap.guard == guard) :=
  rewrite Map.getGroupBy .guard guard naps, NonEmptyList.orEmptyNonEmpty then
    List.filterCongMem naps _ _ (each inNaps => Map.Spec.sameKeyDecide guard each.guard)

--| A minute turns up among some naps' minutes as often as it falls in one of
--| the naps.
theorem napsMinutesCount ∀ (naps: List Nap) (minute: Minute):
    (naps.flatMap .minutes).count (== minute) = naps.count (nap => nap.asleep ≤ minute && minute < nap.awake) :=
  rewrite List.countFlatMap .minutes (== minute) naps,
      List.sumByCong naps _ _ (each => napMinutesCount each minute),
      <- List.countSumBy naps (nap => nap.asleep ≤ minute && minute < nap.awake)

--| How often a guard was asleep at a minute, counted over their own naps.
theorem timesAsleepOwn ∀ (naps: List Nap) (guard: GuardId) (minute: Minute):
    timesAsleep naps guard minute
      = (naps.filter (nap => nap.guard == guard)).count (nap => nap.asleep ≤ minute && minute < nap.awake) :=
  (List.countFilterAnd naps (.guard == guard) (nap => nap.asleep ≤ minute && minute < nap.awake)).flipped

--| A guard's minutes asleep don't change if naps that last no time are
--| dropped.
theorem minutesAsleepSlept ∀ (naps: List Nap) (guard: GuardId):
    minutesAsleep (naps.filter (.length > 0)) guard = minutesAsleep naps guard :=
  let theirs := (nap: Nap) => if nap.guard == guard then nap.awake.value - nap.asleep.value else 0
  calc minutesAsleep (naps.filter (.length > 0)) guard
    _ = (naps.filter (.length > 0)).sumBy theirs := List.sumByFilter _ _ _
    _ = naps.sumBy (nap => if nap.length > 0 then theirs nap else 0) := List.sumByFilter _ _ _
    _ = naps.sumBy theirs := List.sumByCong naps _ _ (nap => cases then arithmetic [napLength nap])
    _ = minutesAsleep naps guard := (List.sumByFilter _ _ _).flipped

--| How often a guard was asleep at a minute doesn't change if naps that last
--| no time are dropped.
theorem timesAsleepSlept ∀ (naps: List Nap) (guard: GuardId) (minute: Minute):
    timesAsleep (naps.filter (.length > 0)) guard minute = timesAsleep naps guard minute :=
  List.countFilter naps _ _ (each holds =>
    let lasts := napLength each
    arithmetic)

--| `score` gives each key of `m` the result of `f` on its entry, and 0 to a
--| key `m` lacks. The strategies compare every guard (and every minute),
--| slept or not, while std's `maxKeysBy` lemmas speak of the map's
--| entries; these bridge the two.
def Scores [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (score: k → Nat): Prop :=
  (∀ (key: k) (value: v) => m.get key = Some value → score key = f key value)
    ∧ (∀ (key: k) => m.get key = None → score key = 0)

--| A winner scores at least as much as any key.
theorem winnerAtLeast ∀ [auto ord: Ord k] [m: Map k v] [f: k → v → Nat] [score: k → Nat]
    (scores: Scores m f score) (winner: k)
    (won: winner ∈ m.maxKeysBy f) (other: k):
    score other ≤ score winner :=
  let (value, there, most) := (Map.memMaxKeysBy m f winner).forward won
  rewrite scores.left winner value there then
    match theirs: m.get other with
      | None => rewrite scores.right other theirs then arithmetic
      | Some otherValue => rewrite scores.left other otherValue theirs then most other otherValue theirs

--| A lone winner that scores anything beats every other key.
theorem onlyWinnerBeats ∀ [auto ord: Ord k] [m: Map k v] [f: k → v → Nat] [score: k → Nat]
    (scores: Scores m f score) (winner: k)
    (won: m.maxKeysBy f = [winner])
    (positive: 0 < score winner) (other: k)
    (differs: other ≠ winner):
    score other < score winner :=
  match theirs: m.get other with
    | None => rewrite scores.right other theirs then positive
    | Some otherValue =>
      let (value, there, beaten) := Map.maxKeysByLone m f winner other otherValue won theirs differs
      rewrite scores.left other otherValue theirs, scores.left winner value there then beaten

--| With two winners tied, no key beats every other.
theorem tiedNoneBeats ∀ [auto ord: Ord k] [m: Map k v] [f: k → v → Nat] [score: k → Nat]
    [first second: k] [rest: List k]
    (scores: Scores m f score)
    (tied: m.maxKeysBy f = [first, second, ..rest]) (best: k)
    (beatsAll: ∀ (other: k) => other ≠ best → score other < score best):
    Void :=
  match bests: m.get best with
    | None =>
      let firstAtLeast := winnerAtLeast scores first (rewrite tied then Inl byComputing) best
      let (_, firstThere, _) := (Map.memMaxKeysBy m f first).forward (rewrite tied then Inl byComputing)
      let differs: first ≠ best := same =>
        (rewrite same, bests at firstThere then Option.someNotNone _ firstThere.flipped)
      let beaten := beatsAll first differs
      let zero := scores.right best bests
      arithmetic
    | Some bestValue => Map.maxKeysByTie m f first second rest tied (
      best,
      bestValue,
      bests,
      (other otherValue theirs differs =>
        let beaten := beatsAll other differs
        rewrite scores.left other otherValue theirs, scores.left best bestValue bests at beaten then beaten)
    )

--| A key that beats every other key is the lone winner.
theorem beaterIsWinner ∀ [auto ord: Ord k] [m: Map k v] [f: k → v → Nat] [score: k → Nat]
    (scores: Scores m f score) (winner: k)
    (won: m.maxKeysBy f = [winner]) (best: k)
    (beatsAll: ∀ (other: k) => other ≠ best → score other < score best):
    best = winner :=
  match same: best == winner with
    | True => same.read
    | False =>
      let atLeast := winnerAtLeast scores winner (rewrite won then Inl byComputing) best
      let beaten := beatsAll winner (isBest => same.read isBest.flipped)
      arithmetic

--| A map with a key scoring anything has winners.
theorem positiveWins ∀ [auto ord: Ord k] [m: Map k v] [f: k → v → Nat] [score: k → Nat]
    (scores: Scores m f score) (key: k)
    (positive: 0 < score key)
    (none: m.maxKeysBy f = []):
    Void :=
  match there: m.get key with
    | Some value => Map.maxKeysByNotNil m f key value there none
    | None =>
      let zero := scores.right key there
      arithmetic

--| `score` is how often `bag` holds each item. A bag counts every item, 0
--| for one it lacks, so its winners compare with every key directly.
def Counted [auto ord: Ord k] (bag: Bag k) (score: k → Nat): Prop := ∀ (key: k) => bag.count key = score key

--| One of a bag's most common items scores at least as much as any key.
theorem countedAtLeast ∀ [auto ord: Ord k] [bag: Bag k] [score: k → Nat]
    (counted: Counted bag score) (winner: k)
    (won: winner ∈ bag.mostCommonAll) (other: k):
    score other ≤ score winner :=
  let (_, most) := (Bag.memMostCommonAll bag winner).forward won
  arithmetic [most other, counted other, counted winner]

--| A bag's only most common item, scoring anything, beats every other key.
theorem countedOnlyBeats ∀ [auto ord: Ord k] [bag: Bag k] [score: k → Nat]
    (counted: Counted bag score) (winner: k)
    (won: bag.mostCommonAll = [winner])
    (positive: 0 < score winner) (other: k)
    (differs: other ≠ winner):
    score other < score winner :=
  let listed: winner ∈ bag.mostCommonAll := rewrite won then Inl byComputing
  rewrite <- counted other, <- counted winner then
    match held: bag.count other with
      | 0 => arithmetic [counted winner, positive]
      | Succ _ =>
        let out: other ∉ bag.mostCommonAll := inList =>
          let inWinner := rewrite won at inList then inList
          match inWinner with
            | Inl same => differs same.flipped
            | Inr nothing => nothing.impossible
        arithmetic [Bag.mostCommonAllLower bag other winner (arithmetic [held]) out listed, held]

--| With two most common items tied, no key beats every other.
theorem countedTiedNoneBeats ∀ [auto ord: Ord k] [bag: Bag k] [score: k → Nat] [first second: k] [rest: List k]
    (counted: Counted bag score)
    (tied: bag.mostCommonAll = [first, second, ..rest]) (best: k)
    (beatsAll: ∀ (other: k) => other ≠ best → score other < score best):
    Void :=
  let firstIn: first ∈ bag.mostCommonAll := rewrite tied then Inl byComputing
  let secondIn: second ∈ bag.mostCommonAll := rewrite tied then Inr (Inl byComputing)
  match firstBest: first == best with
    | False => arithmetic [beatsAll first firstBest.read, countedAtLeast counted first firstIn best]
    | True =>
      match secondBest: second == best with
        | False => arithmetic [beatsAll second secondBest.read, countedAtLeast counted second secondIn best]
        | True =>
          let distinct := Bag.mostCommonAllDistinct bag
          let (firstOut, _) := rewrite tied at distinct then distinct
          firstOut (Inl (Eq.trans secondBest.read firstBest.read.flipped))

--| A bag holding an item that scores anything has a most common item.
theorem countedPositiveWins ∀ [auto ord: Ord k] [bag: Bag k] [score: k → Nat]
    (counted: Counted bag score) (key: k)
    (positive: 0 < score key)
    (none: bag.mostCommonAll = []):
    Void :=
  let empty := (Bag.mostCommonAllNil bag).forward none
  let zero: bag.count key = 0 := rewrite empty then Bag.countEmpty key
  arithmetic [counted key, zero, positive]
