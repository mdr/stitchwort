--| Part 2 is correct, both ways of solving it: an answer is the ID of an
--| intact claim (`part2Sound`, `part2PairwiseSound`), and there is no answer
--| only when no claim is intact (`part2Complete`, `part2PairwiseComplete`).

namespace Aoc.Year2018.Day03.Proofs
import Aoc.Common (Point)
import Aoc.Year2018.Day03 (..)
import Aoc.Year2018.Day03.Spec (..)
import Std (List, Option)

--| A claim is intact when every square inch it contains is covered at most
--| once: a claim at another place containing one would make it twice
--| (`List.countTwoPlaces`).
theorem intactOfOnce ∀ (claims: List Claim) (place: Nat) (claim: Claim)
    (atPlace: claims.get place = Some claim)
    (once: ∀ (point: Point) => claim.rect.contains point → coveredBy claims point ≤ 1):
    Intact claims place claim :=
  (
    atPlace,
    other otherClaim point different atOther inClaim inOther =>
      let twice :=
        List.countTwoPlaces claims
          (.rect.contains point)
          (i := place)
          (j := other)
          (x := claim)
          (y := otherClaim)
          (same => different same.flipped)
          atPlace
          atOther
          inClaim
          inOther
      arithmetic [once point inClaim, twice]
  )

--| An intact claim is the only one covering each square inch it contains:
--| it covers the inch itself, and a second claim covering it would be at
--| another place (`List.otherPlace`).
theorem intactCoveredOnce ∀ (claims: List Claim) (place: Nat) (claim: Claim) (point: Point)
    (intact: Intact claims place claim) (inClaim: claim.rect.contains point):
    coveredBy claims point = 1 :=
  let (atPlace, apart) := intact
  let some := List.countPositive claims (.rect.contains point) claim (List.memOfGet claims place claim atPlace) inClaim
  let notTwice: ¬(2 ≤ coveredBy claims point) := twice =>
    let (other, otherClaim, different, atOther, inOther) :=
      List.otherPlace claims (.rect.contains point) place claim atPlace inClaim twice
    apart other otherClaim point different atOther inClaim inOther
  arithmetic

--| Part 2 is sound: the claim found has a coverage of 1 at every inch it
--| contains (`intactOfOnce`).
theorem part2Sound ∀ (claims: List Claim) (id: Nat)
    (found: solvePart2 claims = Some id):
    ∃ (place: Nat) (claim: Claim) => Intact claims place claim ∧ claim.id = id :=
  let covering := coverage claims
  match c: claims.find (.isIntact covering) with
    | Some claim =>
      let (passes, member) := List.findSome claims (.isIntact covering) claim c
      let (place, atPlace) := List.getOfMem claims claim member
      let intact := intactOfOnce claims place claim atPlace (point inClaim =>
        let once := passes.read point ((memPoints claim.rect point).backward inClaim)
        rewrite coverageAt claims point at once then arithmetic)
      (place, claim, intact, Option.someInjective found)

--| Part 2 is complete: an intact claim has a coverage of 1 at every inch it
--| contains (`intactCoveredOnce`), so `find` would have found it.
theorem part2Complete ∀ (claims: List Claim)
    (none: solvePart2 claims = None)
    (place: Nat) (claim: Claim):
    ¬Intact claims place claim :=
  intact =>
    let covering := coverage claims
    let member := List.memOfGet claims place claim intact.left
    let passes: claim.isIntact covering := point inPoints =>
      rewrite coverageAt claims point,
          intactCoveredOnce claims place claim point intact ((memPoints claim.rect point).forward inPoints)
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
          let checked := passes.read (other, otherClaim) ((List.memWithIndex claims other otherClaim).backward atOther)
          let shares := (overlapsShares claim.rect otherClaim.rect).backward (point, inClaim, inOther)
          rewrite shares at checked then arithmetic
      )
      (place, claim, apart, Option.someInjective found)

theorem part2PairwiseComplete ∀ (claims: List Claim)
    (none: solvePart2Pairwise claims = None)
    (place: Nat) (claim: Claim):
    ¬Intact claims place claim :=
  (atPlace, apart) =>
    let numbered := claims.withIndex
    let passes: isApart numbered (place, claim) := (otherPlace, other) member =>
      match e: otherPlace == place with
        | True => byComputing
        | False =>
          match o: claim.rect.overlaps other.rect with
            | False => byComputing
            | True =>
              let (point, inClaim, inOther) := (overlapsShares claim.rect other.rect).forward o
              let different: otherPlace ≠ place := arithmetic
              (apart otherPlace other point different
                ((List.memWithIndex claims otherPlace other).forward member)
                inClaim
                inOther).impossible
    match c: numbered.find (isApart numbered) with
      | None =>
        List.findNoneNotMem numbered
          (isApart numbered)
          (place, claim)
          passes
          ((List.memWithIndex claims place claim).backward atPlace)
          c
