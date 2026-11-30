--| Idea 2: a quadtree. The fabric is a square of side `2 ^ level`; a region
--| where every square inch has the same count is one `Uniform` node, and any
--| other is split into four quarters, each a square half as wide. A claim
--| that covers a whole region adds 1 to it without visiting its inches, so
--| the work follows a claim's edges rather than its area.
--|
--|   $ stitchwort run Aoc.Year2018.Day03.mainQuadtree < inputs/2018/day03.txt

namespace Aoc.Year2018.Day03
import Aoc.Common (Point)
import Std (Fail, IO, List, Nat, Option)

def mainQuadtree(): {IO, Fail} () :=
  let claims := parseClaims IO.readAll()
  IO.print "Part 1 (quadtree): ${solvePart1Quadtree claims}"
  IO.print "Part 2 (quadtree): ${solvePart2Quadtree claims}"

--| How many claims cover each square inch of a square region. A `Split`'s
--| `extra` counts the claims that cover all four of its quarters, so they
--| needn't be pushed down into them.
type Quad =
  | Uniform (count: Nat)
  | Split (extra: Nat) (topLeft: Quad) (topRight: Quad) (bottomLeft: Quad) (bottomRight: Quad)

--| The square of side `2 ^ level` with its top-left corner at `origin`.
def square (level: Nat) (origin: Point): Rect :=
  { corner = origin, size = { width = Nat.pow 2 level, height = Nat.pow 2 level } }

--| Whether `rect` contains all of `other`.
def Rect.covers (rect other: Rect): Bool :=
  rect.corner.x ≤ other.corner.x
    && other.right ≤ rect.right
    && rect.corner.y ≤ other.corner.y
    && other.bottom ≤ rect.bottom

--| A region's count for everything in it, and its four quarters: a
--| `Uniform` region splits into four quarters with nothing extra.
def Quad.quarters: Quad → (Nat, Quad, Quad, Quad, Quad)
  | Uniform count => (count, Uniform 0, Uniform 0, Uniform 0, Uniform 0)
  | Split extra topLeft topRight bottomLeft bottomRight => (extra, topLeft, topRight, bottomLeft, bottomRight)

--| The region of side `2 ^ level` at `origin`, with one more claim, `rect`.
def Quad.add (quad: Quad) (level: Nat) (origin: Point) (rect: Rect): Quad := match level with
  | _ if !rect.overlaps (square level origin) => quad
  | _ if rect.covers (square level origin) =>
    match quad with
      | Uniform count => Uniform (count + 1)
      | Split extra topLeft topRight bottomLeft bottomRight => Split (extra + 1) topLeft topRight bottomLeft bottomRight
  | Zero => quad
  | Succ below =>
    let half := Nat.pow 2 below
    let (extra, topLeft, topRight, bottomLeft, bottomRight) := quad.quarters
    Split extra
      (topLeft.add below origin rect)
      (topRight.add below { x = origin.x + half, y = origin.y } rect)
      (bottomLeft.add below { x = origin.x, y = origin.y + half } rect)
      (bottomRight.add below { x = origin.x + half, y = origin.y + half } rect)

--| How many square inches of the region have a count of at least `atLeast`,
--| with `above` claims covering the whole region from further up the tree.
def Quad.countAtLeast (quad: Quad) (level above atLeast: Nat): Nat := match quad, level with
  | Uniform count, _ => if above + count ≥ atLeast then Nat.pow 4 level else 0
  | Split extra topLeft topRight bottomLeft bottomRight, Succ below =>
    [topLeft, topRight, bottomLeft, bottomRight] |> .sumBy (.countAtLeast below (above + extra) atLeast)
  | Split _ _ _ _ _, Zero => 0

--| The highest count of any square inch of `rect` within the region, or 0
--| if `rect` misses the region.
def Quad.mostWithin (quad: Quad) (level: Nat) (origin: Point) (rect: Rect) (above: Nat): Nat := match quad, level with
  | _, _ if !rect.overlaps (square level origin) => 0
  | Uniform count, _ => above + count
  | Split extra topLeft topRight bottomLeft bottomRight, Succ below =>
    let half := Nat.pow 2 below
    Nat.max
      (Nat.max
        (topLeft.mostWithin below origin rect (above + extra))
        (topRight.mostWithin below { x = origin.x + half, y = origin.y } rect (above + extra)))
      (Nat.max
        (bottomLeft.mostWithin below { x = origin.x, y = origin.y + half } rect (above + extra))
        (bottomRight.mostWithin below { x = origin.x + half, y = origin.y + half } rect (above + extra)))
  | Split extra _ _ _ _, Zero => above + extra

--| The whole fabric as a quadtree: a square of side `2 ^ level` from the
--| top-left corner, big enough for every claim.
type Quadtree = { level: Nat, root: Quad }

def Quadtree.origin: Point := { x = 0, y = 0 }

def Quadtree.of (claims: List Claim): Quadtree :=
  let extent := claims.map (claim => Nat.max claim.rect.right claim.rect.bottom) |> .foldLeft 0 Nat.max
  let level := Nat.ceilLog2 extent
  { level, root = claims.foldLeft (Uniform 0) (quad claim => quad.add level Quadtree.origin claim.rect) }

def solvePart1Quadtree (claims: List Claim): Nat :=
  let tree := Quadtree.of claims
  tree.root.countAtLeast tree.level 0 2

--| A claim is intact when no square inch of it is covered more than once.
def solvePart2Quadtree (claims: List Claim): Option Nat :=
  let tree := Quadtree.of claims
  claims.find (claim => tree.root.mostWithin tree.level Quadtree.origin claim.rect 0 ≤ 1) |> .map .id
