--| `productOfFirstThree` on a ranking (`Ranks`, in order of count) gives
--| the only answer `TopThree` allows (`firstThreeCorrect`), and fails
--| exactly when there is none (`firstThreeFails`).

namespace Aoc.Year2026.Day01.Proofs
import Aoc.Year2026.Day01 (..)
import Aoc.Year2026.Day01.Spec (..)
import Std (Bool, Eq, Fail, List, Nat, Pair, Result)

-- Std candidate: a fact about list membership ---------------------------------

--| An element of a list's front and back is not among the front and one
--| element of the back.
theorem notMemFrontAnd ∀ (x last: a) (front back: List a)
    (out: x ∉ front ++ back)
    (inBack: last ∈ back):
    x ∉ front ++ [last] :=
  inFrontAndLast =>
    match List.memAppend x front [last] inFrontAndLast with
      | Inl inFront => out (List.memAppendLeft x front back inFront)
      | Inr (Inl same) => out (List.memAppendRight x front back (rewrite <- same then inBack))
      | Inr (Inr none) => none

--| Three different IDs from the list each have an entry in its ranking.
theorem threeEntries ∀ (descending: Bool) (ids: List ContainerId) (ranked: List (ContainerId, Nat))
    (ranks: Ranks ids ranked) (answer: Nat)
    (top: TopThree descending ids answer):
    3 ≤ ranked.length :=
  let (_, every, _) := ranks
  let (a, b, c, distinct, inIds, _) := top
  let drawn: ∀ (id: ContainerId) => id ∈ [a, b, c] → id ∈ ranked.map Pair.fst := id three =>
    List.memMap ranked (id, occurrences ids id) (every id (inIds id three)) Pair.fst
  rewrite <- List.lengthMap ranked Pair.fst then List.distinctLength [a, b, c] _ distinct drawn

--| With the third and fourth tied, no three IDs beat every other. Proof
--| idea: an entry with the third's count that is left out of the three is
--| beaten by all three, so they would all fit in the first two places
--| (`List.distinctLength`); so the third and the tied fourth are both in
--| the three, and the first and second can't both join them, but the one
--| left out is ranked ahead of the third, which can't beat it.
theorem tiedNoTop ∀ (descending: Bool) (ids: List ContainerId) (a b c d: ContainerId)
    (countA countB countC: Nat) (rest: List (ContainerId, Nat))
    (ranks: Ranks ids [(a, countA), (b, countB), (c, countC), ..rest])
    (ordered: List.Pairwise (x y => Ahead descending x.snd y.snd) [(a, countA), (b, countB), (c, countC), ..rest])
    (tied: (d, countC) ∈ rest) (answer: Nat)
    (top: TopThree descending ids answer):
    Void :=
  let (listed, every, distinct) := ranks
  let (aOut, bOut, cOut, _) := distinct
  let (aheadOfA, aheadOfB, aheadOfC, _) := ordered
  let (_, aheadAC, _) := aheadOfA
  let (aheadBC, _) := aheadOfB
  let (x, y, z, three, inIds, beats, _) := top
  let leftOutLoses: ∀ (k: ContainerId) => (k, countC) ∈ [(c, countC), ..rest] → k ∉ [x, y, z] → Void :=
    k later outside =>
      let (kIds, kCount) := listed k countC (Inr (Inr later))
      let front: ∀ (t: ContainerId) => t ∈ [x, y, z] → t ∈ [a, b] := t inThree =>
        let beaten: Beats descending (occurrences ids t) countC := rewrite kCount then beats t k inThree kIds outside
        match every t (inIds t inThree) with
          | Inl same => Inl (Eq.cong Pair.fst same)
          | Inr (Inl same) => Inr (Inl (Eq.cong Pair.fst same))
          | Inr (Inr (Inl same)) =>
            let counts: countC = occurrences ids t := Eq.cong Pair.snd same
            (aheadNotBeaten descending countC _ (rewrite <- counts then aheadRefl descending countC) beaten).impossible
          | Inr (Inr (Inr inRest)) =>
            (aheadNotBeaten descending countC _ (List.allMem _ _ rest aheadOfC inRest) beaten).impossible
      let fits: 3 ≤ 2 := List.distinctLength [x, y, z] [a, b] three front
      Bool.falseNotTrue fits
  let (_, countAIs) := listed a countA (Inl byComputing)
  let (bIds, countBIs) := listed b countB (Inr (Inl byComputing))
  let (_, countCIs) := listed c countC (Inr (Inr (Inl byComputing)))
  if cIn: c ∈ [x, y, z] then
    if dIn: d ∈ [x, y, z] then
      if aIn: a ∈ [x, y, z] then
        if bIn: b ∈ [x, y, z] then
          let dKey := List.memMap rest (d, countC) tied Pair.fst
          let four: [a, b, c, d].Distinct := (
            notMemFrontAnd a d [b, c] (rest.map Pair.fst) aOut dKey,
            notMemFrontAnd b d [c] (rest.map Pair.fst) bOut dKey,
            notMemFrontAnd c d [] (rest.map Pair.fst) cOut dKey,
            (none => none),
            ()
          )
          let inThree: ∀ (t: ContainerId) => t ∈ [a, b, c, d] → t ∈ [x, y, z] := t inFour =>
            match inFour with
              | Inl same => rewrite <- same then aIn
              | Inr (Inl same) => rewrite <- same then bIn
              | Inr (Inr (Inl same)) => rewrite <- same then cIn
              | Inr (Inr (Inr (Inl same))) => rewrite <- same then dIn
              | Inr (Inr (Inr (Inr none))) => none.impossible
          let fits: 4 ≤ 3 := List.distinctLength [a, b, c, d] [x, y, z] four inThree
          Bool.falseNotTrue fits
        else
          let beaten := beats c b cIn bIds bIn
          aheadNotBeaten descending countB countC aheadBC (rewrite countBIs, countCIs then beaten)
      else
        let aIds := (listed a countA (Inl byComputing)).left
        let beaten := beats c a cIn aIds aIn
        aheadNotBeaten descending countA countC aheadAC (rewrite countAIs, countCIs then beaten)
    else leftOutLoses d (Inr tied) dIn
  else leftOutLoses c (Inl byComputing) cIn

--| The answer is the only one `TopThree` allows: the first three entries
--| are different IDs from the list, and every other ID is further down the
--| ranking without tying the third, so the first three beat it.
theorem firstThreeCorrect ∀ (descending: Bool) (ids: List ContainerId) (ranked: List (ContainerId, Nat))
    (ranks: Ranks ids ranked)
    (ordered: List.Pairwise (x y => Ahead descending x.snd y.snd) ranked) (answer: Nat)
    (solved: Fail.toResult (() => productOfFirstThree ranked) = Ok answer):
    TopThree descending ids answer :=
  match ranked with
    | [(a, countA), (b, countB), (c, countC), ..rest] =>
      match untied: rest.any (((_, other)) => other == countC) with
        | False =>
          let (listed, every, distinct) := ranks
          let (aOut, bOut, _, _) := distinct
          let (aheadOfA, aheadOfB, aheadOfC, _) := ordered
          let (_, aheadAC, _) := aheadOfA
          let (aheadBC, _) := aheadOfB
          (
            a,
            b,
            c,
            (
              (inBC => aOut (List.memAppendLeft a [b, c] (rest.map Pair.fst) inBC)),
              (inC => bOut (List.memAppendLeft b [c] (rest.map Pair.fst) inC)),
              (none => none),
              ()
            ),
            (id three =>
              match three with
                | Inl same => rewrite <- same then (listed a countA (Inl byComputing)).left
                | Inr (Inl same) => rewrite <- same then (listed b countB (Inr (Inl byComputing))).left
                | Inr (Inr (Inl same)) => rewrite <- same then (listed c countC (Inr (Inr (Inl byComputing)))).left
                | Inr (Inr (Inr none)) => none.impossible),
            (id other three inIds outside =>
              let inRest: (other, occurrences ids other) ∈ rest := match every other inIds with
                | Inl same => (outside (Inl (Eq.cong Pair.fst same))).impossible
                | Inr (Inl same) => (outside (Inr (Inl (Eq.cong Pair.fst same)))).impossible
                | Inr (Inr (Inl same)) => (outside (Inr (Inr (Inl (Eq.cong Pair.fst same))))).impossible
                | Inr (Inr (Inr later)) => later
              let notTied := (List.anyReadsFalse rest _).forward untied (other, occurrences ids other) inRest
              let thirdAhead := List.allMem _ _ rest aheadOfC inRest
              match three with
                | Inl same =>
                  rewrite <- same, <- (listed a countA (Inl byComputing)).right then
                    beatsPastThird descending countA countC _ aheadAC thirdAhead notTied
                | Inr (Inl same) =>
                  rewrite <- same, <- (listed b countB (Inr (Inl byComputing))).right then
                    beatsPastThird descending countB countC _ aheadBC thirdAhead notTied
                | Inr (Inr (Inl same)) =>
                  rewrite <- same, <- (listed c countC (Inr (Inr (Inl byComputing)))).right then
                    beatsPastThird descending countC countC _ (aheadRefl descending countC) thirdAhead notTied
                | Inr (Inr (Inr none)) => none.impossible),
            (Result.okInjective solved).flipped
          )

--| `productOfFirstThree` fails exactly when no answer is the only one:
--| with fewer than three entries there aren't three different IDs
--| (`threeEntries`), with the third and fourth tied no three beat every
--| other (`tiedNoTop`), and an answer is the only one
--| (`firstThreeCorrect`).
theorem firstThreeFails ∀ (descending: Bool) (ids: List ContainerId) (ranked: List (ContainerId, Nat))
    (ranks: Ranks ids ranked)
    (ordered: List.Pairwise (x y => Ahead descending x.snd y.snd) ranked):
    (∃ (message: Text) => Fail.toResult (() => productOfFirstThree ranked) = Err message)
      ↔ ¬(∃ (answer: Nat) => TopThree descending ids answer) :=
  {
    forward = (message, failed) =>
      (answer, top) =>
        let three := threeEntries descending ids ranked ranks answer top
        match ranked with
          | [(a, countA), (b, countB), (c, countC), ..rest] =>
            match tie: rest.any (((_, other)) => other == countC) with
              | True =>
                let ((d, count), inRest, tied) := (List.anyReads rest _).forward tie
                let same: count = countC := arithmetic
                tiedNoTop descending ids a b c d countA countB countC rest ranks ordered
                  (rewrite <- same then inRest)
                  answer
                  top,
    backward = noAnswer =>
      match result: Fail.toResult (() => productOfFirstThree ranked) with
        | Ok answer =>
          (noAnswer (answer, firstThreeCorrect descending ids ranked ranks ordered answer result)).impossible
        | Err message => (message, result)
  }
