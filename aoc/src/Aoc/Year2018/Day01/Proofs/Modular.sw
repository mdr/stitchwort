--| Part 2 by the repeat lines is correct: when `solvePart2Modular` gives a
--| frequency, it is the first reached twice (`Spec.FirstRepeat`), and when
--| it gives none, none is ever reached twice (`Spec.NeverRepeats`).

namespace Aoc.Year2018.Day01.Proofs
import Aoc.Year2018.Day01 (..)
import Aoc.Year2018.Day01.Spec (..)
import Std (Bool, DecEq, Eq, Int, List, Nat, NonEmptyList, Option, Pair, Set, Stream)

--| A pass's worth of levels: `n` net changes on lift a frequency `n` levels within its group.
theorem placeLift ∀ (net v n: Int)
    (nonzero: net ≠ 0):
    placeOf net (v + n * net) = ((placeOf net v).fst, (placeOf net v).snd + n) :=
  let positive: net.abs ≠ 0 := arithmetic [Int.absNatAbs net]
  match neg: net < 0 with
    | True =>
      let step: net.abs = 0 - net := arithmetic [Int.absNatAbs net]
      let height: 0 - (v + n * net) = (0 - v) + n * net.abs := algebra [n * step]
      let (quotient, remainder) := Int.addMulDivMod (0 - v) net.abs n positive
      rewrite height, remainder, quotient
    | False =>
      let step: net.abs = net := arithmetic [Int.absNatAbs net]
      let height: v + n * net = v + n * net.abs := algebra [n * step]
      let (quotient, remainder) := Int.addMulDivMod v net.abs n positive
      rewrite height, remainder, quotient

--| Two frequencies in one group are as many net changes apart as their levels are.
theorem placesApart ∀ (net u v: Int)
    (nonzero: net ≠ 0)
    (sameGroup: (placeOf net u).fst = (placeOf net v).fst):
    v = u + ((placeOf net v).snd - (placeOf net u).snd) * net :=
  match neg: net < 0 with
    | True =>
      let step: net.abs = 0 - net := arithmetic [Int.absNatAbs net]
      let groups: (0 - u) % net.abs = (0 - v) % net.abs := sameGroup
      let atU := Int.divAddMod (0 - u) net.abs
      let atV := Int.divAddMod (0 - v) net.abs
      algebra [atU, atV, groups, ((0 - u) / net.abs) * step, ((0 - v) / net.abs) * step]
    | False =>
      let step: net.abs = net := arithmetic [Int.absNatAbs net]
      let groups: u % net.abs = v % net.abs := sameGroup
      let atU := Int.divAddMod u net.abs
      let atV := Int.divAddMod v net.abs
      algebra [atU, atV, groups, (u / net.abs) * step, (v / net.abs) * step]

--| Each moment of the first pass is in `Moment.firstPass`.
theorem firstPassHas ∀ (changes: NonEmptyList Int) (k: Nat)
    (within: k < changes.length):
    { position = k, frequency = frequencyAfter changes k } ∈ Moment.firstPass changes :=
  let frequencies := (changes.toList.scanLeft 0 (+)).toList
  let got: (frequencies.take changes.length).get k = Some (frequencyAfter changes k) :=
    calc (frequencies.take changes.length).get k
      _ = frequencies.get k := List.getTake frequencies changes.length k within
      _ = Some ((changes.toList.take k).foldLeft 0 (+)) := List.getScanLeft (+) changes.toList 0 k arithmetic
      _ = Some (frequencyAfter changes k) := rewrite frequencyWithin changes k arithmetic
  let indexed := (List.memWithIndex (frequencies.take changes.length) k (frequencyAfter changes k)).backward got
  List.memMap _ _ indexed (((position, frequency)) => { position, frequency })

--| A moment in `Moment.firstPass` is in the first pass, at the frequency there.
--| It comes from an indexed element of the running sums cut to one pass, so
--| its position is below the pass's length and its frequency is the running
--| sum there (`List.getScanLeft`, `frequencyWithin`).
theorem firstPassMoment ∀ (changes: NonEmptyList Int) (moment: Moment)
    (member: moment ∈ Moment.firstPass changes):
    moment.position < changes.length ∧ moment.frequency = frequencyAfter changes moment.position :=
  let frequencies := (changes.toList.scanLeft 0 (+)).toList
  let pass := frequencies.take changes.length
  let (pair, indexed, made) :=
    List.memMapElim (((position, frequency)) => { position, frequency }) moment pass.withIndex member
  match pair with
    | (i, x) =>
      let got := (List.memWithIndex pass i x).forward indexed
      let size: frequencies.length = Succ changes.length := List.lengthScanLeft changes.toList 0 (+)
      let length: pass.length = changes.length := List.lengthTake frequencies changes.length arithmetic
      let below: i < changes.length := arithmetic [List.getSomeLt pass i x got, length]
      let at: Some x = Some (frequencyAfter changes i) := calc Some x
        _ = pass.get i := got.flipped
        _ = frequencies.get i := List.getTake frequencies changes.length i below
        _ = Some ((changes.toList.take i).foldLeft 0 (+)) := List.getScanLeft (+) changes.toList 0 i arithmetic
        _ = Some (frequencyAfter changes i) := rewrite frequencyWithin changes i arithmetic
      rewrite <- made then (below, Option.someInjective at)

--| The place of each first-pass moment, in order.
def placesOf (changes: NonEmptyList Int): List (Int, Int) :=
  (Moment.firstPass changes).map (moment => placeOf (Pass.ofChanges changes).net moment.frequency)

--| The places of the first pass's moments, the set `Meeting.firsts` searches.
def firstPlaces (changes: NonEmptyList Int): Set (Int, Int) := Set.fromList (placesOf changes)

--| Every first-pass moment's place is among the first pass's places.
theorem firstPlacesHave ∀ (changes: NonEmptyList Int) (moment: Moment)
    (member: moment ∈ Moment.firstPass changes):
    (firstPlaces changes).contains (placeOf (Pass.ofChanges changes).net moment.frequency) = True :=
  let place := placeOf (Pass.ofChanges changes).net moment.frequency
  (Set.containsFromListIff (placesOf changes) place).backward
    (List.memMap (Moment.firstPass changes) moment member (moment =>
      placeOf (Pass.ofChanges changes).net moment.frequency))

--| Each of the first pass's places is a first-pass moment's.
theorem firstPlaceOf ∀ (changes: NonEmptyList Int) (place: (Int, Int))
    (has: (firstPlaces changes).contains place = True):
    ∃ (moment: Moment) => moment ∈ Moment.firstPass changes
      ∧ placeOf (Pass.ofChanges changes).net moment.frequency = place :=
  List.memMapElim
    (moment => placeOf (Pass.ofChanges changes).net moment.frequency)
    place
    (Moment.firstPass changes)
    ((Set.containsFromListIff (placesOf changes) place).forward has)

--| The repeat line from moment `later`, past the first pass, meets the
--| frequency at `earlier`, a first-pass moment.
def LineMeets (changes: NonEmptyList Int) (earlier later: Nat): Prop :=
  earlier < changes.length ∧ changes.length ≤ later ∧ frequencyAfter changes earlier = frequencyAfter changes later

--| A meeting `Moment.meeting` finds is one: the line from `start` meets a
--| first-pass frequency at the meeting's moment, with the meeting's frequency.
--| The place `above` finds is a first-pass moment's, in `start`'s group and
--| `passes` levels higher, so its frequency is `passes` net changes from
--| `start`'s (`placesApart`), as is the frequency `passes` passes after
--| `start` (`frequencyPasses`).
theorem meetingMeets ∀ (changes: NonEmptyList Int) (start: Moment) (meeting: Meeting)
    (nonzero: (Pass.ofChanges changes).net ≠ 0)
    (member: start ∈ Moment.firstPass changes)
    (found: start.meeting (Pass.ofChanges changes).net changes.length (firstPlaces changes) = Some meeting):
    ∃ (earlier: Nat) => LineMeets changes earlier meeting.moment
      ∧ frequencyAfter changes meeting.moment = meeting.frequency :=
  let net := (Pass.ofChanges changes).net
  let place := placeOf net start.frequency
  match above: (firstPlaces changes).above place with
    | Some (group, level) =>
      match same: group == place.fst with
        | True =>
          let sameGroup: group = place.fst := DecEq.sound same
          let (has, after, _) := Set.aboveSome (firstPlaces changes) place (group, level) above
          let higher: place.snd < level := match (Pair.lessIff place.fst group place.snd level).forward after with
            | Inl less => (arithmetic [sameGroup, less]: Void).impossible
            | Inr (_, less) => less
          let passes := (level - place.snd).toNat
          let passesIs: passes.toInt = level - place.snd := Int.toIntToNat _ arithmetic
          let (target, inPass, placed) := firstPlaceOf changes (group, level) has
          let (_, startAt) := firstPassMoment changes start member
          let (targetFirst, targetAt) := firstPassMoment changes target inPass
          let groupIs: (placeOf net target.frequency).fst = group := Eq.cong Pair.fst placed
          let levelIs: (placeOf net target.frequency).snd = level := Eq.cong Pair.snd placed
          let apart := placesApart net start.frequency target.frequency nonzero (arithmetic [groupIs, sameGroup])
          let later := passes * changes.length + start.position
          let lineAt: frequencyAfter changes later = start.frequency + passes.toInt * net :=
            algebra [frequencyPasses changes passes start.position, startAt, passes.toInt * netIsFrequency changes]
          let targetIs: target.frequency = start.frequency + passes.toInt * net :=
            algebra [apart, net * levelIs, net * passesIs]
          let laps: 1 * changes.length ≤ passes * changes.length := Nat.leMulRight 1 passes changes.length arithmetic
          rewrite <- Option.someInjective found then
            (target.position, (targetFirst, arithmetic [laps], arithmetic [targetAt, targetIs, lineAt]), lineAt)

--| Every line meeting comes at or after the first meeting on some moment's
--| line, so the earliest of those is the earliest meeting of all.
--| The meeting's later moment is `q` passes and `r` changes in, so the
--| earlier frequency is `q` levels above `r`'s in its group; `above` finds
--| the nearest first-pass place above `r`'s, which is in the group and at
--| most `q` levels up, so `r`'s line meets it within `q` passes.
theorem firstsReach ∀ (changes: NonEmptyList Int) (earlier later: Nat)
    (nonzero: (Pass.ofChanges changes).net ≠ 0)
    (meets: LineMeets changes earlier later):
    ∃ (meeting: Meeting) => meeting ∈ Meeting.firsts changes ∧ meeting.moment ≤ later :=
  let net := (Pass.ofChanges changes).net
  let length := changes.length
  let (earlierFirst, pastFirst, same) := meets
  let q := later / length
  let r := later % length
  let split: later = q * length + r := Nat.divModEq later length
  let rBelow: r < length := Nat.modLess later length arithmetic
  let lapped: 1 ≤ q :=
    if none: q = 0 then
      let noLaps: q * length = 0 := rewrite none
      (arithmetic [split, noLaps]: Void).impossible
    else arithmetic
  let atLater: frequencyAfter changes later = q.toInt * frequencyAfter changes length + frequencyAfter changes r :=
    (Eq.cong (frequencyAfter changes) split).trans (frequencyPasses changes q r)
  let earlierValue: frequencyAfter changes earlier = frequencyAfter changes r + q.toInt * net :=
    algebra [same, atLater, q.toInt * netIsFrequency changes]
  let start: Moment := { position = r, frequency = frequencyAfter changes r }
  let place := placeOf net start.frequency
  let target: Moment := { position = earlier, frequency = frequencyAfter changes earlier }
  let targetPlace: placeOf net target.frequency = (place.fst, place.snd + q.toInt) :=
    rewrite earlierValue then placeLift net start.frequency q.toInt nonzero
  let hasTarget: (firstPlaces changes).contains (place.fst, place.snd + q.toInt) = True :=
    rewrite <- targetPlace then firstPlacesHave changes target (firstPassHas changes earlier earlierFirst)
  let targetAbove: place < (place.fst, place.snd + q.toInt) :=
    (Pair.lessIff place.fst place.fst place.snd (place.snd + q.toInt)).backward (Inr (byComputing, arithmetic))
  match above: (firstPlaces changes).above place with
    | None =>
      let gone := Set.aboveNone (firstPlaces changes) place above (place.fst, place.snd + q.toInt) targetAbove
      (Bool.falseNotTrue (gone.flipped.trans hasTarget)).impossible
    | Some (group, level) =>
      let (_, after, _) := Set.aboveSome (firstPlaces changes) place (group, level) above
      let (found, atFound, atMost) :=
        Set.aboveLeOfContains (firstPlaces changes) place (place.fst, place.snd + q.toInt) targetAbove hasTarget
      let foundIs: (group, level) = found := Option.someInjective (above.flipped.trans atFound)
      let atMostLevel: (group, level) ≤ (place.fst, place.snd + q.toInt) := rewrite foundIs then atMost
      let (sameGroup, higher, nearer): group = place.fst ∧ place.snd < level ∧ level ≤ place.snd + q.toInt :=
        match (Pair.leIff group place.fst level (place.snd + q.toInt)).forward atMostLevel with
          | Inl below =>
            match (Pair.lessIff place.fst group place.snd level).forward after with
              | Inl less => (arithmetic [below, less]: Void).impossible
              | Inr (equal, _) => (arithmetic [below, equal]: Void).impossible
          | Inr (equal, atMostUp) =>
            match (Pair.lessIff place.fst group place.snd level).forward after with
              | Inl less => (arithmetic [equal, less]: Void).impossible
              | Inr (_, less) => (equal, less, atMostUp)
      let passes := (level - place.snd).toNat
      let meeting: Meeting := { moment = passes * length + r, frequency = start.frequency + passes.toInt * net }
      let found: start.meeting net length (firstPlaces changes) = Some meeting :=
        rewrite above, sameGroup, DecEq.refl place.fst
      let fewer: passes * length ≤ q * length :=
        Nat.leMulRight passes q length (arithmetic [Int.toIntToNat (level - place.snd) arithmetic, nearer])
      (
        meeting,
        List.memFilterMapIntro
          (start => start.meeting net length (firstPlaces changes))
          start
          meeting
          (Moment.firstPass changes)
          (firstPassHas changes r rBelow)
          found,
        arithmetic [split, fewer]
      )

--| With no repeat among the first pass's moments, no two of them have the same frequency.
theorem firstPassDistinct ∀ (changes: NonEmptyList Int)
    (searched: (Stream.cycle changes |> .scan 0 (+)).findRepeat changes.length = None) (x y: Nat)
    (before: x < y)
    (inPass: y < changes.length):
    frequencyAfter changes x ≠ frequencyAfter changes y :=
  equal =>
    Stream.findRepeatNone
      (Stream.cycle changes |> .scan 0 (+))
      changes.length
      searched
      x
      y
      before
      inPass
      (rewrite frequencyAt changes x, frequencyAt changes y then equal)

--| When `solvePart2Modular` gives `frequency`, it is the first frequency
--| reached twice. A repeat within the first pass is the first
--| (`foundIsFirst`); without one, and with no net change, the first pass ends
--| back at 0 at moment `L`; otherwise the earliest meeting is a repeat
--| (`meetingMeets`), and any earlier repeat would slide back along its
--| repeat line to a meeting before it (`repeatFromFirstPass`, `firstsReach`).
theorem modularSome ∀ (changes: NonEmptyList Int) (frequency: Int)
    (found: solvePart2Modular changes = Some frequency):
    FirstRepeat changes frequency :=
  match searched: (Stream.cycle changes |> .scan 0 (+)).findRepeat changes.length with
    | Some r => rewrite <- Option.someInjective found then foundIsFirst changes changes.length r searched
    | None =>
      let apart := firstPassDistinct changes searched
      match still: (Pass.ofChanges changes).net == 0 with
        | True =>
          let ends: frequencyAfter changes changes.length = 0 :=
            (netIsFrequency changes).flipped.trans (DecEq.sound still)
          rewrite <- Option.someInjective found then
            (
              0,
              changes.length,
              NonEmptyList.lengthPos changes,
              frequencyZero changes,
              ends,
              (i j order equal => apart i j order.left order.right equal)
            )
        | False =>
          let nonzero: (Pass.ofChanges changes).net ≠ 0 := DecEq.soundFalse _ _ still
          match earliest: (Meeting.firsts changes).minBy .moment with
            | Some meeting =>
              let (member, least) := List.minBySome (Meeting.firsts changes) Meeting.moment meeting earliest
              let meet := (start: Moment) =>
                start.meeting (Pass.ofChanges changes).net changes.length (firstPlaces changes)
              let (start, startIn, made) := (List.memFilterMap meet meeting (Moment.firstPass changes)).forward member
              let (earlier, (_, _, same), atMoment) := meetingMeets changes start meeting nonzero startIn made
              rewrite <- Option.someInjective found then
                (
                  earlier,
                  meeting.moment,
                  arithmetic,
                  same.trans atMoment,
                  atMoment,
                  (i j order equal =>
                    let (x, y, first, xy, yj, again) := repeatFromFirstPass changes i j order.left equal
                    if inPass: y < changes.length then apart x y xy inPass again
                    else
                      let (other, otherIn, otherBefore) := firstsReach changes x y nonzero (first, arithmetic, again)
                      (arithmetic [least other otherIn, otherBefore, yj, order]: Void))
                )

--| When `solvePart2Modular` gives `None`, no frequency is ever reached
--| twice: a repeat would slide back along its repeat line to one within the
--| first pass (there are none) or to a line meeting, and every line meeting
--| comes at or after one of `Meeting.firsts`, of which there are none.
theorem modularNone ∀ (changes: NonEmptyList Int) (none: solvePart2Modular changes = None): NeverRepeats changes :=
  match searched: (Stream.cycle changes |> .scan 0 (+)).findRepeat changes.length with
    | None =>
      let apart := firstPassDistinct changes searched
      match still: (Pass.ofChanges changes).net == 0 with
        | False =>
          let nonzero: (Pass.ofChanges changes).net ≠ 0 := DecEq.soundFalse _ _ still
          match earliest: (Meeting.firsts changes).minBy .moment with
            | None =>
              let empty := List.minByNone (Meeting.firsts changes) Meeting.moment earliest
              i j before same =>
                let (x, y, first, xy, _, again) := repeatFromFirstPass changes i j before same
                if inPass: y < changes.length then apart x y xy inPass again
                else
                  let (other, otherIn, _) := firstsReach changes x y nonzero (first, arithmetic, again)
                  rewrite empty at otherIn then otherIn

--| Part 2 by the repeat lines is correct both ways: a frequency
--| `solvePart2Modular` gives is the first reached twice, and when it gives
--| none, none is ever reached twice.
theorem modularCorrect ∀ (changes: NonEmptyList Int):
    (∀ (frequency: Int) => solvePart2Modular changes = Some frequency → FirstRepeat changes frequency)
      ∧ (solvePart2Modular changes = None → NeverRepeats changes) :=
  (modularSome changes, modularNone changes)
