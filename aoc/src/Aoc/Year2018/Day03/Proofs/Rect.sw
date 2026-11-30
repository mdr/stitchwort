--| `Rect.overlaps` is true exactly when two rectangles share a square inch.

namespace Aoc.Year2018.Day03.Proofs
import Aoc.Common (Point)
import Aoc.Year2018.Day03 (..)
import Std (List, Nat)

theorem overlapsShares ∀ (rect other: Rect):
    rect.overlaps other ↔ ∃ (point: Point) => rect.contains point ∧ other.contains point :=
  let across := List.rangesShare rect.corner.x rect.right other.corner.x other.right
  let down := List.rangesShare rect.corner.y rect.bottom other.corner.y other.bottom
  {
    forward = (acrossBoth, downBoth) =>
      let (x, inRectX, inOtherX) := across.forward acrossBoth
      let (y, inRectY, inOtherY) := down.forward downBoth
      let (rectLeft, rectRight) := (List.memRange x rect.corner.x rect.right).forward inRectX
      let (otherLeft, otherRight) := (List.memRange x other.corner.x other.right).forward inOtherX
      let (rectTop, rectBottom) := (List.memRange y rect.corner.y rect.bottom).forward inRectY
      let (otherTop, otherBottom) := (List.memRange y other.corner.y other.bottom).forward inOtherY
      ({ x, y }, (rectLeft, rectRight, rectTop, rectBottom), (otherLeft, otherRight, otherTop, otherBottom)),
    backward = (point, (rectLeft, rectRight, rectTop, rectBottom), (otherLeft, otherRight, otherTop, otherBottom)) =>
      (
        across.backward (
          point.x,
          (List.memRange point.x rect.corner.x rect.right).backward (rectLeft, rectRight),
          (List.memRange point.x other.corner.x other.right).backward (otherLeft, otherRight)
        ),
        down.backward (
          point.y,
          (List.memRange point.y rect.corner.y rect.bottom).backward (rectTop, rectBottom),
          (List.memRange point.y other.corner.y other.bottom).backward (otherTop, otherBottom)
        )
      )
  }
