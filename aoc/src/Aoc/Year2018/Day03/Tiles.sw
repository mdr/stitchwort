--| Idea 4: tile splitting. Keep the claimed fabric as a list of tiles that
--| don't overlap, each a rectangle with one count for all of it. A new claim
--| splits every tile it overlaps into the part inside the claim (one more
--| claim) and the parts outside (unchanged), and the part of the claim no
--| tile covered becomes new tiles with count 1. On Matt's input this ends
--| with 6,600 tiles.
--|
--|   $ stitchwort run Aoc.Year2018.Day03.mainTiles < inputs/2018/day03.txt

namespace Aoc.Year2018.Day03
import Std (Fail, IO, List, Nat, Option)

def mainTiles(): {IO, Fail} () :=
  let claims := parseClaims IO.readAll()
  IO.print "Part 1 (tiles): ${solvePart1Tiles claims}"
  IO.print "Part 2 (tiles): ${solvePart2Tiles claims}"

--| A rectangle of fabric covered by `count` claims all over.
type Tile = { rect: Rect, count: Nat }

--| The rectangle from `left` to `right` across and `top` to `bottom` down,
--| the far edges excluded.
def Rect.between (left top right bottom: Nat): Rect :=
  { corner = { x = left, y = top }, size = { width = right - left, height = bottom - top } }

def Rect.area (rect: Rect): Nat := rect.size.width * rect.size.height

--| The square inches the rectangles share, if any.
def Rect.intersection (rect other: Rect): Option Rect :=
  let left := Nat.max rect.corner.x other.corner.x
  let top := Nat.max rect.corner.y other.corner.y
  let right := Nat.min rect.right other.right
  let bottom := Nat.min rect.bottom other.bottom
  if left < right && top < bottom then Some (Rect.between left top right bottom) else None

--| The parts of `rect` outside `hole`, as at most four rectangles that don't
--| overlap: the bands above and below the shared part, and the pieces left
--| and right of it.
def Rect.minus (rect hole: Rect): List Rect := match rect.intersection hole with
  | None => [rect]
  | Some shared =>
    [
      Rect.between rect.corner.x rect.corner.y rect.right shared.corner.y,
      Rect.between rect.corner.x shared.bottom rect.right rect.bottom,
      Rect.between rect.corner.x shared.corner.y shared.corner.x shared.bottom,
      Rect.between shared.right shared.corner.y rect.right shared.bottom
    ]
      |> .filter (piece => piece.area > 0)

--| The tiles with one more claim, `rect`.
def addClaim (tiles: List Tile) (rect: Rect): List Tile :=
  let (touched, untouched) := tiles.partition (.rect.overlaps rect)
  let inside := touched.filterMap (tile =>
    tile.rect.intersection rect |> .map (shared => { rect = shared, count = tile.count + 1 }))
  let outside := [for tile in touched, piece in tile.rect.minus rect => { rect = piece, count = tile.count }]
  let uncovered := touched.foldLeft [rect] (pieces tile => pieces.flatMap (.minus tile.rect))
  untouched ++ inside ++ outside ++ uncovered.map (piece => { rect = piece, count = 1 })

def tilesOf (claims: List Claim): List Tile := claims.foldLeft [] (tiles claim => addClaim tiles claim.rect)

def solvePart1Tiles (claims: List Claim): Nat := tilesOf claims |> .filter (.count > 1) |> .sumBy .rect.area

--| A claim is intact when every tile it overlaps has a count of 1: itself.
def solvePart2Tiles (claims: List Claim): Option Nat :=
  let tiles := tilesOf claims
  claims.find (claim => tiles.all (tile => !tile.rect.overlaps claim.rect || tile.count == 1)) |> .map .id
