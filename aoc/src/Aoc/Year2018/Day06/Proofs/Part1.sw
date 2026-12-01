--| Part 1 is correct: `solvePart1`'s answer is the size of the largest
--| finite area (`part1Correct`), and it has none exactly when every area is
--| infinite (`part1None`).
--|
--| A coordinate that owns a location on the box's edge owns the locations
--| straight out from it too, as far as you like, so its area is infinite
--| (`edgeOwnerInfinite`). Any other coordinate owns only locations in the
--| box, since a location outside has the same owner as the edge location it
--| clamps to (`ownedInBox`), so its area is the box's locations it owns,
--| which `solvePart1` counts (`finiteArea`, `countFiniteOwners`).

namespace Aoc.Year2018.Day06.Proofs
import Aoc.Common (..)
import Aoc.Common.Proofs (
  boxAroundContains,
  boxContains,
  boxLocationsDistinct,
  boxMemEdge,
  boxMemLocations,
  boxOnEdge,
  boxClampOnEdge,
  boxClampThrough,
  boxOutward
)
import Aoc.Year2018.Day06 (..)
import Aoc.Year2018.Day06.Spec (..)
import Std (Bool, DecEq, Eq, List, Map, Nat, NonEmptyList, Option, Set, Void, byDecision)

--| Whether `findNearestCoordinate` names `coordinate` as the location's owner.
def ownerIs (coordinates: List Location) (coordinate location: Location): Bool :=
  match findNearestCoordinate coordinates location with
    | Unique owner => owner == coordinate
    | Tied => False

theorem ownerIsOwns ∀ (coordinates: List Location) (coordinate location: Location):
    ownerIs coordinates coordinate location ↔ Owns coordinates coordinate location :=
  {
    forward = named =>
      match found: findNearestCoordinate coordinates location with
        | Unique owner => nearestToOwns coordinates coordinate location (rewrite <- DecEq.sound named then found),
    backward = owns => rewrite ownsToNearest coordinates coordinate location owns, DecEq.refl coordinate
  }

-- `solvePart1`'s steps, named

--| Each of the box's locations with its nearest coordinate.
def owners (coordinates: NonEmptyList Location): List (Location, NearestCoordinate) :=
  (Box.around coordinates).locations |> .map (location => (location, findNearestCoordinate coordinates.toList location))

--| A location's owner, if it is on the box's edge.
def edgeKeep (box: Box YDown): (Location, NearestCoordinate) → Option Location := match some
  | (location, Unique owner) if box.onEdge location => owner

--| The coordinates nearest a location on the box's edge.
def edgeOwners (coordinates: NonEmptyList Location): Set Location :=
  owners coordinates |> .filterMap (edgeKeep (Box.around coordinates)) |> .toSet

--| A location's owner, unless it owns a location on the edge.
def finiteKeep (infinite: Set Location): (Location, NearestCoordinate) → Option Location := match some
  | (_, Unique owner) if owner ∉ infinite => owner

--| The owners of the box's locations, one entry per location, leaving out the edge's owners.
def finiteOwners (coordinates: NonEmptyList Location): List Location :=
  owners coordinates |> .filterMap (finiteKeep (edgeOwners coordinates))

--| The coordinates that own nothing on the box's edge: the finite areas.
def finiteCoordinates (coordinates: NonEmptyList Location): List Location :=
  coordinates.toList.filter (coordinate => coordinate ∉ edgeOwners coordinates)

--| How many of the box's locations a coordinate with nothing on the edge
--| owns, from the map of counts; 0 for a coordinate that owns none.
def finiteCount (coordinates: NonEmptyList Location) (coordinate: Location): Nat :=
  (Map.counts (finiteOwners coordinates)).getOr coordinate 0

theorem solvePart1Steps ∀ (coordinates: NonEmptyList Location):
    solvePart1 coordinates = (finiteCoordinates coordinates).maximumOf (finiteCount coordinates) :=
  byComputing

--| `finiteCoordinates` lists the coordinates with nothing on the edge.
theorem memFiniteCoordinates ∀ (coordinates: NonEmptyList Location) (coordinate: Location):
    coordinate ∈ finiteCoordinates coordinates
      ↔ coordinate ∈ coordinates.toList ∧ coordinate ∉ edgeOwners coordinates :=
  {
    forward = listed =>
      let (member, kept) := List.memFilter coordinates.toList _ listed
      (member, there => Bool.falseNotTrue (rewrite there at kept then kept)),
    backward = (member, finite) =>
      let absent: (edgeOwners coordinates).contains coordinate = False :=
        match found: (edgeOwners coordinates).contains coordinate with
          | True => (finite found).impossible
          | False => byComputing
      List.memFilterIntro coordinates.toList _ member (rewrite absent)
  }

--| A coordinate with nothing on the edge has its area's size for its count.
theorem finiteCountArea ∀ (coordinates: NonEmptyList Location) (coordinate: Location)
    (finite: coordinate ∉ edgeOwners coordinates):
    AreaOf coordinates.toList coordinate (finiteCount coordinates coordinate) :=
  let area := finiteArea coordinates coordinate finite
  let same: finiteCount coordinates coordinate
    = (Box.around coordinates).locations.count (ownerIs coordinates.toList coordinate) :=
    rewrite Map.getOrCounts coordinate (finiteOwners coordinates) then countFiniteOwners coordinates coordinate finite
  rewrite same then area

theorem edgeKeepSome ∀ (box: Box YDown) (location owner: Location) (nearest: NearestCoordinate)
    (kept: edgeKeep box (location, nearest) = Some owner):
    nearest = Unique owner ∧ box.onEdge location :=
  cases

theorem edgeKeepIntro ∀ (box: Box YDown) (location owner: Location) (onEdge: box.onEdge location):
    edgeKeep box (location, Unique owner) = Some owner :=
  cases

theorem finiteKeepSome ∀ (infinite: Set Location) (location owner: Location) (nearest: NearestCoordinate)
    (kept: finiteKeep infinite (location, nearest) = Some owner):
    nearest = Unique owner ∧ owner ∉ infinite :=
  match nearest with
    | Unique found =>
      match inSet: infinite.contains found with
        | False =>
          let same: found = owner := Option.someInjective kept
          rewrite <- same then (byComputing, there => Bool.falseNotTrue (rewrite inSet at there then there))

--| A coordinate is among the edge's owners just when it owns a location on the box's edge:
--| `toSet`, `filterMap` and `map` each keep exactly what their member lemmas say.
theorem memEdgeOwners ∀ (coordinates: NonEmptyList Location) (owner: Location):
    owner ∈ edgeOwners coordinates
      ↔ ∃ (edge: Location) => (Box.around coordinates).onEdge edge ∧ Owns coordinates.toList owner edge :=
  let box := Box.around coordinates
  let inSet := Set.containsFromListIff ((owners coordinates).filterMap (edgeKeep box)) owner
  let inList := List.memFilterMap (edgeKeep box) owner (owners coordinates)
  {
    forward = there =>
      let (pair, pairIn, kept) := inList.forward (inSet.forward there)
      let (location, _, isPair) := List.memMapElim _ pair _ pairIn
      let (nearest, onEdge) := edgeKeepSome box location owner _ (rewrite <- isPair at kept then kept)
      (location, onEdge, nearestToOwns _ _ _ nearest),
    backward = (edge, onEdge, owns) =>
      let edgeIn: edge ∈ box.locations := (boxMemLocations box edge).backward ((boxOnEdge box edge).forward onEdge).left
      let pairIn := List.memMap box.locations edge edgeIn (location =>
        (location, findNearestCoordinate coordinates.toList location))
      let kept: edgeKeep box (edge, findNearestCoordinate coordinates.toList edge) = Some owner :=
        rewrite ownsToNearest _ _ _ owns then edgeKeepIntro box edge owner onEdge
      inSet.backward (inList.backward (_, pairIn, kept))
  }

--| A coordinate that owns a location on the box's edge owns locations as far
--| out as you like: its area is infinite.
theorem edgeOwnerInfinite ∀ (coordinates: NonEmptyList Location)
    (owner edge: Location) (onEdge: (Box.around coordinates).onEdge edge)
    (owns: Owns coordinates.toList owner edge):
    InfiniteArea coordinates.toList owner :=
  locations =>
    let steps := 1 + locations.sumBy (location => edge.distance location)
    let (far, between, away) := boxOutward (Box.around coordinates) edge onEdge steps
    let farOwned :=
      (ownsThrough coordinates.toList owner far edge (c member =>
            between c (boxAroundContains coordinates c member))).backward owns
    (
      far,
      farOwned,
      farIn =>
        let bound := List.memLeSumBy (location => edge.distance location) locations far farIn
        arithmetic
    )

--| The box around the coordinates isn't empty.
theorem aroundNonempty ∀ (coordinates: NonEmptyList Location):
    (Box.around coordinates).low.x ≤ (Box.around coordinates).high.x
      ∧ (Box.around coordinates).low.y ≤ (Box.around coordinates).high.y :=
  let inside := boxAroundContains coordinates coordinates.head (Inl byComputing)
  let (lowX, highX, lowY, highY) := (boxContains (Box.around coordinates) coordinates.head).forward inside
  (arithmetic, arithmetic)

--| Every location a coordinate that owns nothing on the edge owns is in the box.
theorem ownedInBox ∀ (coordinates: NonEmptyList Location) (owner location: Location)
    (finite: owner ∉ edgeOwners coordinates)
    (owns: Owns coordinates.toList owner location):
    (Box.around coordinates).contains location :=
  let box := Box.around coordinates
  match inside: box.contains location with
    | True => byComputing
    | False =>
      let (onEdge, _) := boxClampOnEdge box location (aroundNonempty coordinates) inside
      let between := (c: Location) (member: c ∈ coordinates.toList) =>
        boxClampThrough box location c (boxAroundContains coordinates c member)
      let ownsEdge := (ownsThrough coordinates.toList owner location (box.clamp location) between).forward owns
      (finite ((memEdgeOwners coordinates owner).backward (box.clamp location, onEdge, ownsEdge))).impossible

--| An owner with nothing on the edge has a finite area: its locations in the box.
theorem finiteArea ∀ (coordinates: NonEmptyList Location) (owner: Location)
    (finite: owner ∉ edgeOwners coordinates):
    AreaOf coordinates.toList owner ((Box.around coordinates).locations.count (ownerIs coordinates.toList owner)) :=
  let box := Box.around coordinates
  (
    box.locations.filter (ownerIs coordinates.toList owner),
    List.distinctFilter _ _ (boxLocationsDistinct box),
    location =>
      {
        forward = member =>
          (ownerIsOwns coordinates.toList owner location).forward
            (List.memFilter box.locations (ownerIs coordinates.toList owner) member).right,
        backward = owns =>
          List.memFilterIntro box.locations
            (ownerIs coordinates.toList owner)
            ((boxMemLocations box location).backward (ownedInBox coordinates owner location finite owns))
            ((ownerIsOwns coordinates.toList owner location).backward owns)
      },
    List.lengthFilter _ _
  )

--| For an owner with nothing on the edge, `finiteKeep` keeps its locations.
theorem finiteKeepOwner ∀ (coordinates: List Location) (infinite: Set Location) (owner location: Location)
    (finite: owner ∉ infinite):
    (finiteKeep infinite (location, findNearestCoordinate coordinates location) == Some owner)
      = ownerIs coordinates owner location :=
  match findNearestCoordinate coordinates location with
    | Tied => byComputing
    | Unique found =>
      match inSet: infinite.contains found with
        | False => byComputing
        | True =>
          match same: found == owner with
            | False => byComputing
            | True => (finite (rewrite DecEq.sound same at inSet then inSet)).impossible

--| For an owner of something on the edge, `finiteKeep` keeps nothing.
theorem finiteKeepEdge ∀ (infinite: Set Location) (owner location: Location) (nearest: NearestCoordinate)
    (infiniteOwner: owner ∈ infinite):
    (finiteKeep infinite (location, nearest) == Some owner) = False :=
  match nearest with
    | Tied => byComputing
    | Unique found =>
      match inSet: infinite.contains found with
        | True => byComputing
        | False =>
          match same: found == owner with
            | False => byComputing
            | True =>
              let there: found ∈ infinite := rewrite DecEq.sound same then infiniteOwner
              (Bool.falseNotTrue (rewrite inSet at there then there)).impossible

--| An owner with nothing on the edge is listed once for each location it owns in the box.
theorem countFiniteOwners ∀ (coordinates: NonEmptyList Location) (owner: Location)
    (finite: owner ∉ edgeOwners coordinates):
    (finiteOwners coordinates).count (== owner)
      = (Box.around coordinates).locations.count (ownerIs coordinates.toList owner) :=
  let keep := finiteKeep (edgeOwners coordinates)
  calc (finiteOwners coordinates).count (== owner)
    _ = (owners coordinates).count (pair => keep pair == Some owner) := List.countFilterMapEq keep owner _
    _ = (Box.around coordinates).locations.count (location =>
        keep (location, findNearestCoordinate coordinates.toList location) == Some owner) := List.countMap _ _ _
    _ = (Box.around coordinates).locations.count (ownerIs coordinates.toList owner) :=
      List.countCongMem _ _ _ (location _ =>
        finiteKeepOwner coordinates.toList (edgeOwners coordinates) owner location finite)

--| An owner of something on the edge isn't listed.
theorem countEdgeOwners ∀ (coordinates: NonEmptyList Location) (owner: Location)
    (infinite: owner ∈ edgeOwners coordinates):
    (finiteOwners coordinates).count (== owner) = 0 :=
  let keep := finiteKeep (edgeOwners coordinates)
  rewrite List.countFilterMapEq keep owner (owners coordinates) then
    List.countNone _ _ (pair _ =>
      match pair with | (location, nearest) => finiteKeepEdge (edgeOwners coordinates) owner location nearest infinite)

--| A finite area has only one size.
theorem areaUnique ∀ (coordinates: List Location) (owner: Location) (size other: Nat)
    (area: AreaOf coordinates owner size)
    (otherArea: AreaOf coordinates owner other):
    size = other :=
  let (listed, distinct, members, length) := area
  let (otherListed, otherDistinct, otherMembers, otherLength) := otherArea
  let into := List.distinctLength listed otherListed distinct (location member =>
    (otherMembers location).backward ((members location).forward member))
  let back := List.distinctLength otherListed listed otherDistinct (location member =>
    (members location).backward ((otherMembers location).forward member))
  arithmetic

--| An area isn't both finite and infinite.
theorem areaNotInfinite ∀ (coordinates: List Location) (owner: Location) (size: Nat)
    (area: AreaOf coordinates owner size)
    (infinite: InfiniteArea coordinates owner):
    Void :=
  let (listed, _, members, _) := area
  let (location, owns, missing) := infinite listed
  missing ((members location).backward owns)

--| What `finiteOwners` lists is a coordinate with nothing on the edge.
theorem memFiniteOwners ∀ (coordinates: NonEmptyList Location) (owner: Location)
    (listed: owner ∈ finiteOwners coordinates):
    owner ∈ coordinates.toList ∧ owner ∉ edgeOwners coordinates :=
  let (pair, pairIn, kept) :=
    (List.memFilterMap (finiteKeep (edgeOwners coordinates)) owner (owners coordinates)).forward listed
  let (location, _, isPair) := List.memMapElim _ pair _ pairIn
  let (nearest, finite) :=
    finiteKeepSome (edgeOwners coordinates) location owner _ (rewrite <- isPair at kept then kept)
  (ownsMem _ _ location (nearestToOwns _ _ _ nearest), finite)

--| The puzzle's example, coordinates A to F.
def exampleCoordinates: NonEmptyList Location := {
  head = { x = 1, y = 1 },
  tail = [{ x = 1, y = 6 }, { x = 8, y = 3 }, { x = 3, y = 4 }, { x = 5, y = 5 }, { x = 8, y = 9 }]
}

--| `memFiniteOwners` applies: in the example, D at 3, 4 owns nothing on the edge.
theorem memFiniteOwnersExample: ({ x = 3, y = 4 }: Location) ∈ exampleCoordinates.toList
      ∧ ({ x = 3, y = 4 }: Location) ∉ edgeOwners exampleCoordinates :=
  memFiniteOwners exampleCoordinates { x = 3, y = 4 } byDecision

--| `solvePart1`'s answer is the largest finite area.
--|
--| The answer is the largest of the counts of the coordinates with nothing
--| on the edge, and such a coordinate's count is its area
--| (`finiteCountArea`); an owner of something on the edge has an infinite
--| area (`edgeOwnerInfinite`), so isn't a finite area.
theorem part1Some ∀ (coordinates: NonEmptyList Location) (size: Nat)
    (solved: solvePart1 coordinates = Some size):
    LargestFiniteArea coordinates.toList size :=
  let (most, atMost) :=
    List.maximumSome
      ((finiteCoordinates coordinates).map (finiteCount coordinates))
      size
      (rewrite solvePart1Steps coordinates at solved then solved)
  let (owner, listed, counted) := List.memMapElim _ size _ most
  let (member, finite) := (memFiniteCoordinates coordinates owner).forward listed
  (
    (owner, member, rewrite counted at finiteCountArea coordinates owner finite),
    other otherSize otherIn otherArea =>
      if infinite: other ∈ edgeOwners coordinates then
        let (edge, onEdge, owns) := (memEdgeOwners coordinates other).forward infinite
        (areaNotInfinite _ other otherSize otherArea (edgeOwnerInfinite coordinates other edge onEdge owns)).impossible
      else
        let otherSame := areaUnique _ other _ _ otherArea (finiteCountArea coordinates other infinite)
        let otherListed := (memFiniteCoordinates coordinates other).backward (otherIn, infinite)
        let bound :=
          atMost
            (finiteCount coordinates other)
            (List.memMap (finiteCoordinates coordinates) other otherListed (finiteCount coordinates))
        arithmetic
  )

--| Part 1's answer is the size of the largest finite area.
theorem part1Correct ∀ (coordinates: NonEmptyList Location) (size: Nat)
    (solved: solvePart1 coordinates = Some size):
    LargestFiniteArea coordinates.toList size :=
  part1Some coordinates size solved

--| Part 1 has no answer exactly when every area is infinite. An empty area
--| (two coordinates at the same place) is finite, of size 0, so it gives
--| the answer 0.
--|
--| An owner of something on the edge has an infinite area; any other
--| coordinate is in the list `solvePart1` takes the largest count of.
theorem part1None ∀ (coordinates: NonEmptyList Location):
    solvePart1 coordinates = None
      ↔ ∀ (coordinate: Location) => coordinate ∈ coordinates.toList → InfiniteArea coordinates.toList coordinate :=
  {
    forward = none =>
      coordinate member =>
        if infinite: coordinate ∈ edgeOwners coordinates then
          let (edge, onEdge, owns) := (memEdgeOwners coordinates coordinate).forward infinite
          edgeOwnerInfinite coordinates coordinate edge onEdge owns
        else
          (List.maximumNone
            ((finiteCoordinates coordinates).map (finiteCount coordinates))
            (rewrite solvePart1Steps coordinates at none then none)
            (finiteCount coordinates coordinate)
            (List.memMap
              (finiteCoordinates coordinates)
              coordinate
              ((memFiniteCoordinates coordinates coordinate).backward (member, infinite))
              (finiteCount coordinates))).impossible,
    backward = all =>
      match found: solvePart1 coordinates with
        | None => byComputing
        | Some size =>
          let (most, _) :=
            List.maximumSome
              ((finiteCoordinates coordinates).map (finiteCount coordinates))
              size
              (rewrite solvePart1Steps coordinates at found then found)
          let (owner, listed, counted) := List.memMapElim _ size _ most
          let (member, finite) := (memFiniteCoordinates coordinates owner).forward listed
          (areaNotInfinite _ owner _ (finiteCountArea coordinates owner finite) (all owner member)).impossible
  }
