--| Part 2 is correct, both ways of solving it: an answer is the ID of an
--| intact claim (`part2Sound`, `part2PairwiseSound`), and there is no answer
--| only when no claim is intact (`part2Complete`, `part2PairwiseComplete`).

namespace Aoc.Year2018.Day03.Proofs
import Aoc.Year2018.Day03 (..)
import Aoc.Year2018.Day03.Spec (..)
import Std (List, Option)

--| Part 2 is sound: the claim found has a coverage of 1 at every inch it
--| contains, so no claim at another place contains any of them
--| (`List.countTwoPlaces` would make the coverage 2).
theorem part2Sound ∀ (claims: List Claim) (id: Nat)
    (found: solvePart2 claims = Some id):
    ∃ (place: Nat) (claim: Claim) => Intact claims place claim ∧ claim.id = id :=
  let covering := coverage claims
  match c: claims.find (.isIntact covering) with
    | Some claim =>
      let (passes, member) := List.findSome claims (.isIntact covering) claim c
      let (place, atPlace) := List.getOfMem claims claim member
      let apart: Intact claims place claim := (
        atPlace,
        other otherClaim point different atOther inClaim inOther =>
          let once :=
            (List.allReads claim.rect.points (inch => covering.getOr inch 0 == 1)).forward passes point
              ((memPoints claim.rect point).backward inClaim)
          let twice: 2 ≤ coveredBy claims point :=
            List.countTwoPlaces claims
              (.rect.contains point)
              place
              other
              claim
              otherClaim
              (same => different same.flipped)
              atPlace
              atOther
              inClaim
              inOther
          rewrite coverageAt claims point at once then (arithmetic: Void)
      )
      (place, claim, apart, Option.someInjective found)

--| Part 2 is complete: an intact claim has a coverage of 1 at every inch it
--| contains, since it covers the inch itself and a second claim covering it
--| would be at another place (`List.otherPlace`); so `find` would have found it.
theorem part2Complete ∀ (claims: List Claim)
    (none: solvePart2 claims = None)
    (place: Nat) (claim: Claim):
    ¬Intact claims place claim :=
  (atPlace, apart) =>
    let covering := coverage claims
    let member := List.memOfGet claims place claim atPlace
    let passes: claim.isIntact covering :=
      (List.allReads claim.rect.points (point => covering.getOr point 0 == 1)).backward (point inPoints =>
        let inClaim := (memPoints claim.rect point).forward inPoints
        let once: 0 < coveredBy claims point := List.countPositive claims (.rect.contains point) claim member inClaim
        let notTwice: ¬(2 ≤ coveredBy claims point) := twice =>
          let (other, otherClaim, different, atOther, inOther) :=
            List.otherPlace claims (.rect.contains point) place claim atPlace inClaim twice
          apart other otherClaim point different atOther inClaim inOther
        rewrite coverageAt claims point then arithmetic)
    match c: claims.find (.isIntact covering) with
      | None => List.findNoneNotMem claims (.isIntact covering) claim passes member c

theorem part2PairwiseSound ∀ (claims: List Claim) (id: Nat)
    (found: solvePart2Pairwise claims = Some id):
    ∃ (place: Nat) (claim: Claim) => Intact claims place claim ∧ claim.id = id :=
  let numbered := claims.withIndex
  match c: numbered.find (isApart numbered) with
    | Some (place, claim) =>
      let (passes, member) := List.findSome numbered (isApart numbered) (place, claim) c
      let apart: Intact claims place claim := (
        (List.memWithIndex claims place claim).forward member,
        other otherClaim point different atOther inClaim inOther =>
          let checked :=
            (List.allReads numbered _).forward passes
              (other, otherClaim)
              ((List.memWithIndex claims other otherClaim).backward atOther)
          let shares := (overlapsShares claim.rect otherClaim.rect).backward (point, inClaim, inOther)
          rewrite shares at checked then (arithmetic: Void)
      )
      (place, claim, apart, Option.someInjective found)

theorem part2PairwiseComplete ∀ (claims: List Claim)
    (none: solvePart2Pairwise claims = None)
    (place: Nat) (claim: Claim):
    ¬Intact claims place claim :=
  (atPlace, apart) =>
    let numbered := claims.withIndex
    let passes: isApart numbered (place, claim) := (List.allReads numbered _).backward ((otherPlace, other) member =>
      match e: otherPlace == place with
        | True => byComputing
        | False =>
          match o: claim.rect.overlaps other.rect with
            | False => byComputing
            | True =>
              let (point, inClaim, inOther) := (overlapsShares claim.rect other.rect).forward o
              let different: otherPlace ≠ place := same => (arithmetic: Void)
              (apart otherPlace other point different
                ((List.memWithIndex claims otherPlace other).forward member)
                inClaim
                inOther).impossible)
    match c: numbered.find (isApart numbered) with
      | None =>
        List.findNoneNotMem numbered
          (isApart numbered)
          (place, claim)
          passes
          ((List.memWithIndex claims place claim).backward atPlace)
          c
